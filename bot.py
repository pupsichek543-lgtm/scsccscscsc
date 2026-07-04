#!/usr/bin/env python3
"""
MEXC Futures Pump Sniper Bot v3 "GODMODE" — двухступенчатый детектор пампов.

СТУПЕНЬ 1 (быстрый скан, все ~700 пар каждые 10с):
  1. Рост цены на нескольких таймфреймах (30с / 1м / 3м / 5м)
  2. Аномалия объёма (z-score против собственного базлайна монеты)
  3. Ускорение цены (памп разгоняется, а не затухает)
  4. Рост открытого интереса (заходят новые деньги)
  5. Непрерывность роста (серия зелёных тиков, а не вик)
  6. Фильтр "уже сдувается" (откат от хая импульса)

СТУПЕНЬ 2 (глубокая проверка кандидатов — стакан + лента сделок):
  7. Дисбаланс стакана (биды давят на аски)
  8. Крупные плотности: стены бидов под ценой (поддержка) и стены асков над ценой
  9. Агрессия тейкеров: доля рыночных ПОКУПОК в ленте сделок
 10. Спред (узкий спред = здоровый рынок, можно заходить)

Итоговый скоринг 0..15. Алерт только при score >= MIN_SCORE.
"""

import asyncio
import json
import logging
import math
import os
import time
from collections import deque
from dataclasses import dataclass, field

import aiohttp
from telegram import Update
from telegram.constants import ParseMode
from telegram.ext import (
    Application,
    CommandHandler,
    ContextTypes,
)

# ==================== КОНФИГ ====================

BOT_TOKEN = os.environ.get(
    "TELEGRAM_BOT_TOKEN",
    "8631514262:AAFIDcXmOI3CylLd_UUT5e4s4kcJ4sR_jtI",
)

MEXC_BASE = "https://contract.mexc.com/api/v1/contract"
MEXC_TICKER_URL = f"{MEXC_BASE}/ticker"
MEXC_DETAIL_URL = f"{MEXC_BASE}/detail"
MEXC_DEPTH_URL = f"{MEXC_BASE}/depth/{{symbol}}?limit=50"
MEXC_DEALS_URL = f"{MEXC_BASE}/deals/{{symbol}}?limit=100"

POLL_INTERVAL = 10          # секунд между опросами MEXC
HISTORY_SECONDS = 1200      # храним 20 минут истории

# Ступень 1: базовые пороги роста (проценты)
PUMP_1M = 1.8
PUMP_3M = 3.2
PUMP_5M = 4.5

MIN_VOL_DELTA_1M = 25_000   # минимум $25k нового объёма за минуту
MIN_AMOUNT_24H = 150_000    # минимум $150k суточного оборота
VOL_ZSCORE_MIN = 2.5        # объём за минуту >= 2.5 сигмы от базлайна
BASE_SCORE_MIN = 5          # минимальный скоринг ступени 1 (из 10), чтобы стать кандидатом

# Ступень 2: стакан и лента
MAX_DEEP_CHECKS = 6         # максимум глубоких проверок за цикл
WALL_MULT = 8.0             # плотность = уровень в 8+ раз толще среднего уровня стакана
MIN_WALL_USD = 15_000       # и не меньше $15k
BUY_RATIO_GOOD = 0.62       # >= 62% рыночных покупок в ленте — сильная агрессия
BUY_RATIO_BAD = 0.45        # < 45% покупок — памп без покупателей, режем сигнал
IMBALANCE_GOOD = 1.4        # биды в 1.4+ раза тяжелее асков (топ-20 уровней)
SPREAD_MAX_PCT = 0.35       # спред больше 0.35% — неликвидный стакан, входить опасно

MIN_SCORE = 8               # итоговый минимум (из 15) для алерта
GOD_SCORE = 12              # "БОЖЕСТВЕННЫЙ" сигнал

RETRACE_MAX = 0.30
ALERT_COOLDOWN = 600
REALERT_MULT = 1.8
WARMUP_TICKS = 12

SUBSCRIBERS_FILE = os.path.join(os.path.dirname(__file__), "subscribers.json")

logging.basicConfig(
    format="%(asctime)s [%(levelname)s] %(name)s: %(message)s",
    level=logging.INFO,
)
logging.getLogger("httpx").setLevel(logging.WARNING)
log = logging.getLogger("pump-sniper")

# ==================== СОСТОЯНИЕ ====================


@dataclass
class SymbolState:
    # deque of (timestamp, price, amount24, holdVol)
    history: deque = field(default_factory=lambda: deque(maxlen=200))
    vol_baseline: deque = field(default_factory=lambda: deque(maxlen=90))
    last_alert_ts: float = 0.0
    last_alert_change: float = 0.0
    ticks: int = 0


states: dict[str, SymbolState] = {}
contract_size: dict[str, float] = {}
subscribers: set[int] = set()
stats = {
    "ticks": 0, "alerts": 0, "filtered": 0, "deep_checks": 0,
    "deep_rejected": 0, "started": time.time(), "symbols": 0,
}


def load_subscribers() -> None:
    try:
        with open(SUBSCRIBERS_FILE, "r") as f:
            subscribers.update(json.load(f))
        log.info("Загружено подписчиков: %d", len(subscribers))
    except (FileNotFoundError, json.JSONDecodeError):
        pass


def save_subscribers() -> None:
    try:
        with open(SUBSCRIBERS_FILE, "w") as f:
            json.dump(sorted(subscribers), f)
    except OSError as e:
        log.error("Не удалось сохранить подписчиков: %s", e)


# ==================== СТУПЕНЬ 1: БЫСТРЫЙ ДЕТЕКТОР ====================


def snapshot_at(hist: deque, seconds_ago: float, now: float):
    target = now - seconds_ago
    best = None
    for row in hist:
        if row[0] <= target:
            best = row
        else:
            break
    return best


def zscore(value: float, baseline: deque) -> float:
    if len(baseline) < 12:
        return 0.0
    mean = sum(baseline) / len(baseline)
    var = sum((x - mean) ** 2 for x in baseline) / len(baseline)
    std = math.sqrt(var)
    if std <= 0:
        return 10.0 if value > 0 else 0.0
    return (value - mean) / std


def detect_pump(symbol: str, st: SymbolState, now: float):
    """Ступень 1: многофакторный скоринг 0..10. Возвращает dict кандидата или None."""
    hist = st.history
    if len(hist) < 4 or st.ticks < WARMUP_TICKS:
        return None

    last_ts, last_price, last_amount, last_oi = hist[-1]

    ref_30s = snapshot_at(hist, 30, now)
    ref_1m = snapshot_at(hist, 60, now)
    ref_3m = snapshot_at(hist, 180, now)
    ref_5m = snapshot_at(hist, 300, now)

    def pct(ref):
        if not ref or ref[1] <= 0:
            return 0.0
        return (last_price - ref[1]) / ref[1] * 100.0

    ch_30s, ch_1m, ch_3m, ch_5m = pct(ref_30s), pct(ref_1m), pct(ref_3m), pct(ref_5m)
    vol_1m = max((last_amount - ref_1m[2]) if ref_1m else 0.0, 0.0)

    triggered = None
    if ref_1m and ch_1m >= PUMP_1M:
        triggered = ("1m", ch_1m)
    elif ref_3m and ch_3m >= PUMP_3M:
        triggered = ("3m", ch_3m)
    elif ref_5m and ch_5m >= PUMP_5M:
        triggered = ("5m", ch_5m)

    if not triggered:
        return None

    if vol_1m < MIN_VOL_DELTA_1M:
        stats["filtered"] += 1
        return None

    vol_z = zscore(vol_1m, st.vol_baseline)
    if vol_z < VOL_ZSCORE_MIN:
        stats["filtered"] += 1
        return None

    window_rows = [r for r in hist if r[0] >= now - 300]
    if window_rows:
        w_high = max(r[1] for r in window_rows)
        w_low = min(r[1] for r in window_rows)
        impulse = w_high - w_low
        if impulse > 0:
            retrace = (w_high - last_price) / impulse
            if retrace > RETRACE_MAX:
                stats["filtered"] += 1
                return None

    score = 0

    if vol_z >= 6:
        score += 3
    elif vol_z >= 4:
        score += 2
    else:
        score += 1

    accel = ch_30s >= max(ch_1m * 0.45, 0.5)
    if accel:
        score += 2

    tf_hits = sum([ch_1m >= PUMP_1M, ch_3m >= PUMP_3M * 0.7, ch_5m >= PUMP_5M * 0.6])
    score += min(tf_hits - 1, 2) if tf_hits > 1 else 0

    oi_growth = 0.0
    if ref_3m and ref_3m[3] > 0 and last_oi > 0:
        oi_growth = (last_oi - ref_3m[3]) / ref_3m[3] * 100.0
        if oi_growth >= 1.0:
            score += 2
        elif oi_growth >= 0.3:
            score += 1

    recent = [r[1] for r in hist if r[0] >= now - 70]
    green_ratio = 0.0
    if len(recent) >= 3:
        ups = sum(1 for a, b in zip(recent, recent[1:]) if b >= a)
        green_ratio = ups / (len(recent) - 1)
        if green_ratio >= 0.7:
            score += 1

    if score < BASE_SCORE_MIN:
        stats["filtered"] += 1
        return None

    return {
        "symbol": symbol,
        "window": triggered[0],
        "change": triggered[1],
        "ch_30s": ch_30s,
        "ch_1m": ch_1m,
        "ch_3m": ch_3m,
        "ch_5m": ch_5m,
        "price": last_price,
        "vol_1m": vol_1m,
        "vol_z": vol_z,
        "oi_growth": oi_growth,
        "green_ratio": green_ratio,
        "accel": accel,
        "base_score": score,
        "amount24": last_amount,
    }


# ==================== СТУПЕНЬ 2: СТАКАН + ЛЕНТА ====================


def usd_of(symbol: str, price: float, contracts: float) -> float:
    return price * contracts * contract_size.get(symbol, 1.0)


def analyze_depth(symbol: str, depth: dict, last_price: float) -> dict:
    """Анализ стакана: дисбаланс, спред, крупные плотности (стены)."""
    asks = depth.get("asks") or []
    bids = depth.get("bids") or []
    out = {
        "ok": False, "imbalance": 0.0, "spread_pct": 99.0,
        "bid_walls": [], "ask_walls": [],
        "bid_usd": 0.0, "ask_usd": 0.0,
    }
    if not asks or not bids:
        return out

    best_ask, best_bid = float(asks[0][0]), float(bids[0][0])
    mid = (best_ask + best_bid) / 2
    if mid <= 0:
        return out
    out["spread_pct"] = (best_ask - best_bid) / mid * 100.0

    top_bids = bids[:20]
    top_asks = asks[:20]
    bid_usd = sum(usd_of(symbol, float(p), float(v)) for p, v, *_ in top_bids)
    ask_usd = sum(usd_of(symbol, float(p), float(v)) for p, v, *_ in top_asks)
    out["bid_usd"], out["ask_usd"] = bid_usd, ask_usd
    out["imbalance"] = bid_usd / ask_usd if ask_usd > 0 else 10.0

    # Поиск плотностей: уровень, который в WALL_MULT раз толще среднего уровня
    all_levels = [(float(p), float(v)) for p, v, *_ in (bids[:50] + asks[:50])]
    sizes = [usd_of(symbol, p, v) for p, v in all_levels]
    avg_level = (sum(sizes) / len(sizes)) if sizes else 0.0

    def find_walls(levels, side):
        walls = []
        for p, v, *_ in levels[:50]:
            p, v = float(p), float(v)
            usd = usd_of(symbol, p, v)
            if usd >= max(avg_level * WALL_MULT, MIN_WALL_USD):
                dist = abs(p - last_price) / last_price * 100.0
                walls.append({"price": p, "usd": usd, "dist_pct": dist, "side": side})
        walls.sort(key=lambda w: w["usd"], reverse=True)
        return walls[:3]

    out["bid_walls"] = find_walls(bids, "bid")
    out["ask_walls"] = find_walls(asks, "ask")
    out["ok"] = True
    return out


def analyze_deals(symbol: str, deals: list) -> dict:
    """Анализ ленты: доля агрессивных (рыночных) покупок по объёму в USD."""
    buy_usd = sell_usd = 0.0
    for d in deals:
        p, v, t = float(d.get("p", 0)), float(d.get("v", 0)), d.get("T")
        usd = usd_of(symbol, p, v)
        if t == 1:
            buy_usd += usd
        elif t == 2:
            sell_usd += usd
    total = buy_usd + sell_usd
    return {
        "ok": total > 0,
        "buy_ratio": (buy_usd / total) if total > 0 else 0.0,
        "buy_usd": buy_usd,
        "sell_usd": sell_usd,
        "trades": len(deals),
    }


async def deep_check(session: aiohttp.ClientSession, sig: dict):
    """Ступень 2: качаем стакан и ленту, добавляем до 5 баллов, режем мусор."""
    symbol = sig["symbol"]
    stats["deep_checks"] += 1
    timeout = aiohttp.ClientTimeout(total=8)
    try:
        async with session.get(MEXC_DEPTH_URL.format(symbol=symbol), timeout=timeout) as r1:
            depth_raw = await r1.json()
        async with session.get(MEXC_DEALS_URL.format(symbol=symbol), timeout=timeout) as r2:
            deals_raw = await r2.json()
    except Exception as e:
        log.warning("deep_check %s: сеть %s — пропускаю ступень 2", symbol, e)
        # Сеть упала — не режем сигнал, просто без бонусов стакана
        sig["score"] = sig["base_score"]
        sig["depth"] = None
        sig["flow"] = None
        return sig

    depth = analyze_depth(symbol, (depth_raw or {}).get("data") or {}, sig["price"])
    flow = analyze_deals(symbol, (deals_raw or {}).get("data") or [])

    score = sig["base_score"]

    # --- Жёсткие срезы ступени 2 ---
    if depth["ok"] and depth["spread_pct"] > SPREAD_MAX_PCT:
        stats["deep_rejected"] += 1
        return None  # стакан дырявый, вход = проскальзывание
    if flow["ok"] and flow["buy_ratio"] < BUY_RATIO_BAD:
        stats["deep_rejected"] += 1
        return None  # рост без покупателей — манипуляция/вынос, не входим

    # --- Бонусные баллы (до +5) ---
    # Агрессия тейкеров (до 2)
    if flow["ok"]:
        if flow["buy_ratio"] >= 0.72:
            score += 2
        elif flow["buy_ratio"] >= BUY_RATIO_GOOD:
            score += 1

    if depth["ok"]:
        # Дисбаланс стакана в сторону бидов (до 2)
        if depth["imbalance"] >= 2.2:
            score += 2
        elif depth["imbalance"] >= IMBALANCE_GOOD:
            score += 1

        # Плотность бидов под ценой = поддержка (1)
        near_bid_wall = next(
            (w for w in depth["bid_walls"] if w["dist_pct"] <= 1.5), None
        )
        if near_bid_wall:
            score += 1

        # Толстая стена асков ПРЯМО над ценой без покупателей — предупреждение
        blocking_wall = next(
            (w for w in depth["ask_walls"]
             if w["dist_pct"] <= 0.6 and w["usd"] >= MIN_WALL_USD * 3),
            None,
        )
        if blocking_wall and flow.get("buy_ratio", 1.0) < BUY_RATIO_GOOD:
            score -= 1  # стену некому пробивать

    sig["score"] = min(score, 15)
    sig["depth"] = depth
    sig["flow"] = flow
    if sig["score"] < MIN_SCORE:
        stats["deep_rejected"] += 1
        return None
    return sig


# ==================== ФОРМАТ АЛЕРТА ====================


def fmt_usd(v: float) -> str:
    if v >= 1_000_000_000:
        return f"${v / 1_000_000_000:.2f}B"
    if v >= 1_000_000:
        return f"${v / 1_000_000:.2f}M"
    if v >= 1_000:
        return f"${v / 1_000:.1f}K"
    return f"${v:.0f}"


def fmt_price(p: float) -> str:
    if p >= 100:
        return f"{p:,.2f}"
    if p >= 1:
        return f"{p:.4f}"
    return f"{p:.8f}".rstrip("0")


def build_alert(sig: dict, extra: dict) -> str:
    sym = sig["symbol"]
    pretty = sym.replace("_", "/")
    funding = extra.get("fundingRate", 0) * 100
    rf24 = extra.get("riseFallRate", 0) * 100
    score = sig["score"]

    if score >= GOD_SCORE:
        grade, stars = "БОЖЕСТВЕННЫЙ СИГНАЛ", "⚡⚡⚡"
    elif score >= 10:
        grade, stars = "СНАЙПЕРСКИЙ", "🔥🔥🔥"
    else:
        grade, stars = "СИЛЬНЫЙ", "🔥🔥"

    factors = [f"объём <b>{sig['vol_z']:.1f}σ</b>"]
    if sig["accel"]:
        factors.append("памп <b>ускоряется</b>")
    if sig["oi_growth"] >= 0.3:
        factors.append(f"OI <b>+{sig['oi_growth']:.2f}%</b>")
    if sig["green_ratio"] >= 0.7:
        factors.append(f"{sig['green_ratio'] * 100:.0f}% зелёных тиков")

    lines = [
        f"🚨 <b>{grade}</b> {stars}",
        f"⭐ Скор: <b>{score}/15</b>",
        "",
        f"🪙 <b>{pretty}</b> (Futures)",
        f"⚡ Триггер: <b>+{sig['change']:.2f}%</b> за {sig['window']}",
        "",
        f"📈 30с: <b>{sig['ch_30s']:+.2f}%</b> | 1м: <b>{sig['ch_1m']:+.2f}%</b> | "
        f"3м: <b>{sig['ch_3m']:+.2f}%</b> | 5м: <b>{sig['ch_5m']:+.2f}%</b>",
        f"💰 Цена: <b>{fmt_price(sig['price'])}</b>",
        f"📊 Объём 1м: <b>{fmt_usd(sig['vol_1m'])}</b> | 24ч: <b>{fmt_usd(sig['amount24'])}</b>",
        f"💸 Фандинг: <b>{funding:+.4f}%</b> | 24ч: <b>{rf24:+.2f}%</b>",
    ]

    flow = sig.get("flow")
    if flow and flow.get("ok"):
        lines += [
            "",
            f"🥊 Агрессия покупок: <b>{flow['buy_ratio'] * 100:.0f}%</b> "
            f"(куплено {fmt_usd(flow['buy_usd'])} / продано {fmt_usd(flow['sell_usd'])})",
        ]

    depth = sig.get("depth")
    if depth and depth.get("ok"):
        lines.append(
            f"⚖️ Стакан: биды {fmt_usd(depth['bid_usd'])} vs аски {fmt_usd(depth['ask_usd'])} "
            f"(дисбаланс <b>x{depth['imbalance']:.2f}</b>) | спред {depth['spread_pct']:.3f}%"
        )
        if depth["bid_walls"]:
            w = depth["bid_walls"][0]
            lines.append(
                f"🟢 Плотность БИД: <b>{fmt_usd(w['usd'])}</b> @ {fmt_price(w['price'])} "
                f"(-{w['dist_pct']:.2f}% от цены) — поддержка"
            )
        if depth["ask_walls"]:
            w = depth["ask_walls"][0]
            lines.append(
                f"🔴 Плотность АСК: <b>{fmt_usd(w['usd'])}</b> @ {fmt_price(w['price'])} "
                f"(+{w['dist_pct']:.2f}%) — цель/сопротивление"
            )

    lines += [
        "",
        f"🧠 Факторы: {', '.join(factors)}",
        "",
        f"🔗 <a href=\"https://futures.mexc.com/exchange/{sym}\">Открыть на MEXC</a>",
    ]
    return "\n".join(lines)


# ==================== МОНИТОРИНГ ====================


async def fetch_tickers(session: aiohttp.ClientSession):
    async with session.get(MEXC_TICKER_URL, timeout=aiohttp.ClientTimeout(total=15)) as resp:
        data = await resp.json()
    if not data.get("success"):
        raise RuntimeError(f"MEXC API error: {data}")
    return data["data"]


async def load_contract_sizes(session: aiohttp.ClientSession) -> None:
    try:
        async with session.get(MEXC_DETAIL_URL, timeout=aiohttp.ClientTimeout(total=20)) as resp:
            data = await resp.json()
        for c in data.get("data", []):
            sym, cs = c.get("symbol"), c.get("contractSize")
            if sym and cs:
                contract_size[sym] = float(cs)
        log.info("Загружено contractSize для %d контрактов", len(contract_size))
    except Exception as e:
        log.error("Не удалось загрузить contract detail: %s", e)


async def monitor_loop(app: Application) -> None:
    log.info("Мониторинг MEXC Futures v3 GODMODE запущен (интервал %dс)", POLL_INTERVAL)
    async with aiohttp.ClientSession() as session:
        await load_contract_sizes(session)
        while True:
            try:
                tickers = await fetch_tickers(session)
                now = time.time()
                stats["ticks"] += 1
                stats["symbols"] = len(tickers)
                candidates = []
                ticker_by_sym = {}

                for t in tickers:
                    sym = t.get("symbol")
                    price = t.get("lastPrice")
                    amount24 = t.get("amount24", 0)
                    hold_vol = t.get("holdVol", 0) or 0
                    if not sym or not price or not sym.endswith("_USDT"):
                        continue
                    if amount24 < MIN_AMOUNT_24H:
                        continue

                    ticker_by_sym[sym] = t
                    st = states.setdefault(sym, SymbolState())
                    st.ticks += 1
                    st.history.append((now, float(price), float(amount24), float(hold_vol)))

                    while st.history and now - st.history[0][0] > HISTORY_SECONDS:
                        st.history.popleft()

                    ref_1m = snapshot_at(st.history, 60, now)
                    if ref_1m:
                        st.vol_baseline.append(max(float(amount24) - ref_1m[2], 0.0))

                    in_cooldown = now - st.last_alert_ts < ALERT_COOLDOWN

                    sig = detect_pump(sym, st, now)
                    if not sig:
                        continue
                    if in_cooldown and sig["change"] < st.last_alert_change * REALERT_MULT:
                        continue
                    candidates.append(sig)

                # Ступень 2: глубокая проверка лучших кандидатов
                candidates.sort(key=lambda s: s["base_score"], reverse=True)
                confirmed = []
                if candidates:
                    batch = candidates[:MAX_DEEP_CHECKS]
                    results = await asyncio.gather(
                        *(deep_check(session, s) for s in batch),
                        return_exceptions=True,
                    )
                    for res in results:
                        if isinstance(res, Exception):
                            log.warning("deep_check exception: %s", res)
                            continue
                        if res:
                            confirmed.append(res)

                for sig in confirmed:
                    sym = sig["symbol"]
                    st = states[sym]
                    st.last_alert_ts = now
                    st.last_alert_change = sig["change"]
                    stats["alerts"] += 1
                    text = build_alert(sig, ticker_by_sym.get(sym, {}))
                    log.info(
                        "ALERT %s +%.2f%% (%s) score=%d/15 z=%.1f buy=%.0f%%",
                        sym, sig["change"], sig["window"], sig["score"], sig["vol_z"],
                        (sig.get("flow") or {}).get("buy_ratio", 0) * 100,
                    )
                    for chat_id in list(subscribers):
                        try:
                            await app.bot.send_message(
                                chat_id,
                                text,
                                parse_mode=ParseMode.HTML,
                                disable_web_page_preview=True,
                            )
                        except Exception as e:
                            msg = str(e).lower()
                            if "blocked" in msg or "chat not found" in msg or "deactivated" in msg:
                                subscribers.discard(chat_id)
                                save_subscribers()
                                log.info("Удалён недоступный подписчик %s", chat_id)
                            else:
                                log.warning("Ошибка отправки %s: %s", chat_id, e)

            except asyncio.CancelledError:
                raise
            except Exception as e:
                log.error("Ошибка мониторинга: %s", e)

            await asyncio.sleep(POLL_INTERVAL)


# ==================== КОМАНДЫ ====================


async def cmd_start(update: Update, context: ContextTypes.DEFAULT_TYPE) -> None:
    chat_id = update.effective_chat.id
    is_new = chat_id not in subscribers
    subscribers.add(chat_id)
    save_subscribers()
    await update.message.reply_html(
        "⚡ <b>MEXC Pump Sniper v3 GODMODE активирован!</b>\n\n"
        + ("✅ Ты подписан на снайперские алерты.\n\n" if is_new else "✅ Ты уже был подписан.\n\n")
        + "Двухступенчатая детекция по <b>10 факторам</b>:\n\n"
        "<b>Ступень 1 — импульс:</b>\n"
        f"⚡ Рост +{PUMP_1M}%/1м, +{PUMP_3M}%/3м или +{PUMP_5M}%/5м\n"
        f"📊 Аномалия объёма ≥ {VOL_ZSCORE_MIN}σ\n"
        "🚀 Ускорение, рост OI, непрерывность, отсев виков\n\n"
        "<b>Ступень 2 — стакан и лента (подтверждение входа):</b>\n"
        "🥊 Агрессия рыночных покупок в ленте сделок\n"
        "⚖️ Дисбаланс стакана в сторону бидов\n"
        "🟢 Крупные плотности-поддержки под ценой\n"
        "🔴 Стены сопротивления над ценой (цели)\n"
        f"🛡 Отсев дырявых стаканов (спред > {SPREAD_MAX_PCT}%) и роста без покупателей\n\n"
        f"Алерт только при скоре ≥ <b>{MIN_SCORE}/15</b>.\n"
        f"Скор ≥ {GOD_SCORE} = <b>БОЖЕСТВЕННЫЙ СИГНАЛ</b> ⚡\n\n"
        "Команды:\n"
        "/status — статус и статистика\n"
        "/top — топ-10 растущих монет сейчас\n"
        "/stop — отписаться"
    )


async def cmd_stop(update: Update, context: ContextTypes.DEFAULT_TYPE) -> None:
    chat_id = update.effective_chat.id
    subscribers.discard(chat_id)
    save_subscribers()
    await update.message.reply_html("🔕 Алерты отключены. Включить снова — /start")


async def cmd_status(update: Update, context: ContextTypes.DEFAULT_TYPE) -> None:
    uptime = int(time.time() - stats["started"])
    h, m = uptime // 3600, (uptime % 3600) // 60
    await update.message.reply_html(
        "📡 <b>Статус бота (v3 GODMODE)</b>\n\n"
        f"⏱ Аптайм: <b>{h}ч {m}м</b>\n"
        f"🔍 Пар под наблюдением: <b>{stats['symbols']}</b>\n"
        f"🔄 Циклов сканирования: <b>{stats['ticks']}</b>\n"
        f"🚨 Алертов отправлено: <b>{stats['alerts']}</b>\n"
        f"🛡 Срезано ступенью 1: <b>{stats['filtered']}</b>\n"
        f"🔬 Глубоких проверок стакана: <b>{stats['deep_checks']}</b>\n"
        f"🗡 Срезано стаканом/лентой: <b>{stats['deep_rejected']}</b>\n"
        f"👥 Подписчиков: <b>{len(subscribers)}</b>\n\n"
        f"⚙️ Импульс: 1м ≥ {PUMP_1M}% | 3м ≥ {PUMP_3M}% | 5м ≥ {PUMP_5M}%\n"
        f"⚙️ Объём ≥ {VOL_ZSCORE_MIN}σ | Покупки ≥ {BUY_RATIO_BAD * 100:.0f}% | "
        f"Спред ≤ {SPREAD_MAX_PCT}%\n"
        f"⚙️ Мин. скор: {MIN_SCORE}/15 | Божественный: {GOD_SCORE}+"
    )


async def cmd_top(update: Update, context: ContextTypes.DEFAULT_TYPE) -> None:
    now = time.time()
    movers = []
    for sym, st in states.items():
        if len(st.history) < 3:
            continue
        ref = snapshot_at(st.history, 300, now)
        if not ref or ref[1] <= 0:
            continue
        last = st.history[-1][1]
        ch = (last - ref[1]) / ref[1] * 100.0
        movers.append((ch, sym, last))
    movers.sort(reverse=True)
    if not movers:
        await update.message.reply_html("⏳ Собираю данные, попробуй через минуту.")
        return
    lines = ["🔥 <b>Топ-10 за 5 минут</b>\n"]
    for i, (ch, sym, price) in enumerate(movers[:10], 1):
        lines.append(f"{i}. <b>{sym.replace('_', '/')}</b>  {ch:+.2f}%  ({fmt_price(price)})")
    await update.message.reply_html("\n".join(lines))


# ==================== ЗАПУСК ====================


async def post_init(app: Application) -> None:
    load_subscribers()
    app.create_task(monitor_loop(app))


def main() -> None:
    app = Application.builder().token(BOT_TOKEN).post_init(post_init).build()
    app.add_handler(CommandHandler("start", cmd_start))
    app.add_handler(CommandHandler("stop", cmd_stop))
    app.add_handler(CommandHandler("status", cmd_status))
    app.add_handler(CommandHandler("top", cmd_top))
    log.info("Бот v3 GODMODE запускается...")
    app.run_polling(allowed_updates=Update.ALL_TYPES, drop_pending_updates=True)


if __name__ == "__main__":
    main()
