"""
FRDX Crypto Pro Signals -> Telegram bot
--------------------------------------
TradingView indicator "FRDX BTC Pro Signals" ka same logic (8 checks ka score,
Normal / Strong signal, ATR wala SL + 3 Targets) Python me.
Delta Exchange ki free public API se candles leta hai aur signal aane par
Telegram par message bhejta hai.

Sirf Python ki built-in libraries use hoti hain, kuch install nahi karna.

Environment variables:
  TELEGRAM_TOKEN    BotFather se mila token            (zaroori)
  TELEGRAM_CHAT_ID  aapka Telegram chat id              (zaroori)
  SYMBOLS           comma se alag coins, default "BTCUSD,ETHUSD,SOLUSD,XRPUSD,ZECUSD,LTCUSD,DOGEUSD,BNBUSD"
  TIMEFRAME         default "15m"  (1m,3m,5m,15m,30m,1h,2h,4h,6h,1d)
  HTF               default "4h"   (higher timeframe trend filter)
  DELTA_API         default "https://api.india.delta.exchange"
  LOOP=1            script lagatar chalti rahe (phone / PC ke liye)
  LOOP_MINUTES=330  itne minute tak lagatar chalo, phir band (GitHub ke liye)
  TEST=1            sirf ek test message bhejo
"""

import bisect
import hashlib
import html
import json
import os
import re
import time
import xml.etree.ElementTree as ET
from email.utils import parsedate_to_datetime
import urllib.parse
import urllib.request
from datetime import datetime, timedelta, timezone

# ---------------- SETTINGS (indicator jaisi) ----------------
NORM_TH = 5
STRONG_TH = 7
EMA_FAST, EMA_SLOW, EMA_TREND = 9, 21, 200
RSI_LEN = 14
ST_FACTOR, ST_ATR = 3.0, 10
ADX_LEN, ADX_TH = 14, 20
VOL_LEN, VOL_MULT = 20, 1.5
ATR_LEN, SL_MULT = 14, 1.5
TP1_R, TP2_R, TP3_R = 1.0, 2.0, 3.0

DEFAULT_SYMBOLS = "BTCUSD,ETHUSD,SOLUSD,XRPUSD,ZECUSD,LTCUSD,DOGEUSD,BNBUSD"
SYMBOLS = [x.strip().upper() for x in os.environ.get("SYMBOLS", DEFAULT_SYMBOLS).split(",") if x.strip()]
TIMEFRAME = os.environ.get("TIMEFRAME", "15m")
HTF = os.environ.get("HTF", "4h")
API = os.environ.get("DELTA_API", "https://api.india.delta.exchange").rstrip("/")
TOKEN = os.environ.get("TELEGRAM_TOKEN", "")
CHAT_ID = os.environ.get("TELEGRAM_CHAT_ID", "")
STATE_FILE = os.environ.get("STATE_FILE", os.path.join(os.path.dirname(os.path.abspath(__file__)), "state.json"))

LTF_BARS = 1500   # EMA 200 ko settle hone ke liye kaafi history
HTF_BARS = 400
MAX_LOOKBACK_BARS = 2  # sirf taaza signal bhejo, purane chhoote hue nahi
EXIT_OPP_SCORE = 4     # trade ke ulta score itna ho jaye to emergency exit

RES_SEC = {"1m": 60, "3m": 180, "5m": 300, "15m": 900, "30m": 1800, "1h": 3600,
           "2h": 7200, "4h": 14400, "6h": 21600, "1d": 86400}
IST = timezone(timedelta(hours=5, minutes=30))

# ---------------- NEWS SETTINGS ----------------
NEWS_FEEDS = [
    ("Cointelegraph", "https://cointelegraph.com/rss"),
    ("CoinDesk", "https://www.coindesk.com/arc/outboundfeeds/rss/"),
    ("Decrypt", "https://decrypt.co/feed"),
]
NEWS_EVERY_SEC = 300        # har 5 minute news check
NEWS_MAX_AGE_MIN = 180      # 3 ghante se purani news nahi bhejni
NEWS_MIN_SCORE = 2          # kam se kam itna bullish/bearish jhukav ho tabhi bhejo
NEWS_MAX_PER_CHECK = 4      # ek baar me zyada se zyada itni news

COIN_WORDS = {
    "BTCUSD": ["bitcoin", "btc"],
    "ETHUSD": ["ethereum", "ether", "eth"],
    "SOLUSD": ["solana", "sol"],
    "XRPUSD": ["xrp", "ripple"],
    "ZECUSD": ["zcash", "zec"],
    "LTCUSD": ["litecoin", "ltc"],
    "DOGEUSD": ["dogecoin", "doge"],
    "BNBUSD": ["bnb", "binance coin"],
}
# Poore market wali news (Fed, SEC, ETF...) -> BTC aur ETH par asar
MARKET_WORDS = ["crypto market", "federal reserve", "fed", "interest rate", "rate cut", "rate hike",
                "inflation", "cpi", "sec", "etf", "liquidation", "liquidations"]
BULL_WORDS = {
    "approve": 2, "approved": 2, "approval": 2, "inflow": 2, "inflows": 2, "surge": 2, "surges": 2,
    "rally": 2, "rallies": 2, "soar": 2, "soars": 2, "jump": 1, "jumps": 1, "gain": 1, "gains": 1,
    "record high": 2, "all-time high": 2, "breakout": 1, "adoption": 1, "partnership": 1,
    "launch": 1, "launches": 1, "upgrade": 1, "rate cut": 2, "bullish": 2, "buys": 1,
    "accumulate": 1, "accumulation": 1, "reserve": 1, "listing": 1, "rebound": 1, "recovers": 1,
}
BEAR_WORDS = {
    "hack": 3, "hacked": 3, "exploit": 3, "exploited": 3, "stolen": 2, "lawsuit": 2, "sues": 2,
    "sued": 2, "ban": 2, "bans": 2, "banned": 2, "crash": 2, "crashes": 2, "plunge": 2, "plunges": 2,
    "tumble": 2, "tumbles": 2, "drop": 1, "drops": 1, "falls": 1, "slump": 2, "outflow": 2,
    "outflows": 2, "liquidation": 2, "liquidations": 2, "delist": 2, "delisting": 2, "reject": 2,
    "rejects": 2, "rejected": 2, "rate hike": 2, "sell-off": 2, "selloff": 2, "investigation": 1,
    "probe": 1, "fraud": 2, "bankrupt": 2, "bankruptcy": 2, "bearish": 2, "dump": 1, "crackdown": 2,
    "seizure": 1, "seized": 1,
}
HIGH_IMPACT = ["hack", "exploit", "etf", "sec", "fed", "federal reserve", "rate cut", "rate hike",
               "ban", "bankrupt", "lawsuit", "approval", "approved"]

LAST_TECH = {}  # coin -> chart ki taaza halat (news message me dikhane ke liye)


# ---------------- DATA ----------------
def http_json(url, data=None):
    req = urllib.request.Request(url, data=data, headers={"User-Agent": "frdx-signal-bot"})
    with urllib.request.urlopen(req, timeout=30) as r:
        return json.loads(r.read().decode())


def fetch_candles(symbol, res, bars):
    """Sirf band ho chuki candles lautata hai (purani se nayi)."""
    step = RES_SEC[res]
    end = int(time.time())
    start = end - bars * step
    rows = {}
    chunk = 1000
    s = start
    while s < end:
        e = min(s + chunk * step, end)
        q = urllib.parse.urlencode({"resolution": res, "symbol": symbol, "start": s, "end": e})
        data = http_json(f"{API}/v2/history/candles?{q}")
        if not data.get("success", True):
            raise RuntimeError(f"Delta API error ({symbol}): {data}")
        for c in data.get("result") or []:
            rows[int(c["time"])] = c
        s = e
    now = time.time()
    out = []
    for t in sorted(rows):
        if t + step > now:  # abhi ban rahi candle chhod do (repaint nahi)
            continue
        c = rows[t]
        out.append({"time": t, "open": float(c["open"]), "high": float(c["high"]),
                    "low": float(c["low"]), "close": float(c["close"]),
                    "volume": float(c.get("volume") or 0)})
    if len(out) < 250:
        raise RuntimeError(f"{symbol} {res} ki sirf {len(out)} candles mili, kam se kam 250 chahiye")
    return out


# ---------------- INDICATORS (Pine jaise) ----------------
def _seeded_ma(src, n, alpha):
    """Pine ta.ema / ta.rma: pehle n values ka SMA se start, phir smoothing."""
    out = [None] * len(src)
    prev, buf = None, []
    for i, v in enumerate(src):
        if prev is None:
            if v is None:
                buf = []
                continue
            buf.append(v)
            if len(buf) == n:
                prev = sum(buf) / n
                out[i] = prev
        else:
            if v is None:
                out[i] = prev
                continue
            prev = alpha * v + (1 - alpha) * prev
            out[i] = prev
    return out


def ema(src, n):
    return _seeded_ma(src, n, 2.0 / (n + 1))


def rma(src, n):
    return _seeded_ma(src, n, 1.0 / n)


def sma(src, n):
    out = [None] * len(src)
    for i in range(n - 1, len(src)):
        w = src[i - n + 1:i + 1]
        if None not in w:
            out[i] = sum(w) / n
    return out


def true_range(h, l, c, handle_na):
    tr = []
    for i in range(len(c)):
        if i == 0:
            tr.append(h[0] - l[0] if handle_na else None)
        else:
            tr.append(max(h[i] - l[i], abs(h[i] - c[i - 1]), abs(l[i] - c[i - 1])))
    return tr


def rsi(c, n):
    up_src, dn_src = [None], [None]
    for i in range(1, len(c)):
        ch = c[i] - c[i - 1]
        up_src.append(max(ch, 0.0))
        dn_src.append(-min(ch, 0.0))
    up, dn = rma(up_src, n), rma(dn_src, n)
    out = []
    for u, d in zip(up, dn):
        if u is None or d is None:
            out.append(None)
        elif d == 0:
            out.append(100.0)
        elif u == 0:
            out.append(0.0)
        else:
            out.append(100 - 100 / (1 + u / d))
    return out


def macd_hist(c, fast=12, slow=26, sig=9):
    f, s = ema(c, fast), ema(c, slow)
    line = [None if a is None or b is None else a - b for a, b in zip(f, s)]
    sl = ema(line, sig)
    return [None if a is None or b is None else a - b for a, b in zip(line, sl)]


def supertrend_dir(h, l, c, factor, atr_len):
    atr = rma(true_range(h, l, c, True), atr_len)
    n = len(c)
    upper, lower, st, direction = [None] * n, [None] * n, [None] * n, [None] * n
    for i in range(n):
        if atr[i] is None:
            direction[i] = 1
            continue
        src = (h[i] + l[i]) / 2
        ub, lb = src + factor * atr[i], src - factor * atr[i]
        prev_l = lower[i - 1] if i > 0 and lower[i - 1] is not None else 0.0
        prev_u = upper[i - 1] if i > 0 and upper[i - 1] is not None else 0.0
        c1 = c[i - 1] if i > 0 else None
        lb = lb if (lb > prev_l or (c1 is not None and c1 < prev_l)) else prev_l
        ub = ub if (ub < prev_u or (c1 is not None and c1 > prev_u)) else prev_u
        lower[i], upper[i] = lb, ub
        prev_st = st[i - 1] if i > 0 else None
        if i == 0 or atr[i - 1] is None:
            d = 1
        elif prev_st == prev_u:
            d = -1 if c[i] > ub else 1
        else:
            d = 1 if c[i] < lb else -1
        direction[i] = d
        st[i] = lb if d == -1 else ub
    return direction


def dmi(h, l, c, n, smooth):
    plus_dm, minus_dm = [None], [None]
    for i in range(1, len(c)):
        up, dn = h[i] - h[i - 1], l[i - 1] - l[i]
        plus_dm.append(up if (up > dn and up > 0) else 0.0)
        minus_dm.append(dn if (dn > up and dn > 0) else 0.0)
    trur = rma(true_range(h, l, c, False), n)
    p_s, m_s = rma(plus_dm, n), rma(minus_dm, n)
    plus, minus, dx = [], [], []
    for t, p, m in zip(trur, p_s, m_s):
        if t is None or p is None or m is None or t == 0:
            plus.append(None); minus.append(None); dx.append(None)
            continue
        pp, mm = 100 * p / t, 100 * m / t
        s = pp + mm
        plus.append(pp); minus.append(mm)
        dx.append(abs(pp - mm) / (s if s != 0 else 1))
    adx = [None if v is None else 100 * v for v in rma(dx, smooth)]
    return plus, minus, adx


def gt(a, b):
    return a is not None and b is not None and a > b


def lt(a, b):
    return a is not None and b is not None and a < b


# ---------------- SIGNAL ENGINE ----------------
def compute(ltf, htf):
    o = [x["open"] for x in ltf]
    h = [x["high"] for x in ltf]
    l = [x["low"] for x in ltf]
    c = [x["close"] for x in ltf]
    v = [x["volume"] for x in ltf]
    t = [x["time"] for x in ltf]

    ema_f, ema_s, ema_t = ema(c, EMA_FAST), ema(c, EMA_SLOW), ema(c, EMA_TREND)
    r = rsi(c, RSI_LEN)
    hist = macd_hist(c)
    st_dir = supertrend_dir(h, l, c, ST_FACTOR, ST_ATR)
    di_p, di_m, adx = dmi(h, l, c, ADX_LEN, ADX_LEN)
    vol_avg = sma(v, VOL_LEN)
    atr = rma(true_range(h, l, c, True), ATR_LEN)

    # Higher timeframe: pichli BAND 4h candle ka EMA21 / EMA50 (repaint nahi)
    hc = [x["close"] for x in htf]
    ht = [x["time"] for x in htf]
    h_fast, h_slow = ema(hc, 21), ema(hc, 50)
    hstep = RES_SEC[HTF]

    def htf_vals(ts):
        idx = bisect.bisect_right(ht, ts) - 1
        if idx < 0:
            return None, None
        k = idx if ts >= ht[idx] + hstep else idx - 1  # containing bar se pichli band bar
        if k < 0:
            return None, None
        return h_fast[k], h_slow[k]

    last_sig = 0
    trade = None
    signals = []
    rows = []
    for i in range(len(c)):
        hf, hs = htf_vals(t[i])
        htf_bull, htf_bear = gt(hf, hs), lt(hf, hs)
        st_bull = st_dir[i] is not None and st_dir[i] < 0
        vol_spike = gt(v[i], None if vol_avg[i] is None else vol_avg[i] * VOL_MULT)
        hprev = hist[i - 1] if i > 0 else None

        # (check, weight) - Surety ke liye har check ka wazan
        bull_checks = [
            (htf_bull, 15),
            (st_bull, 15),
            (gt(c[i], ema_t[i]), 15),
            (gt(ema_f[i], ema_s[i]), 10),
            (gt(hist[i], 0) and gt(hist[i], hprev), 10),
            (gt(adx[i], ADX_TH) and gt(di_p[i], di_m[i]), 15),
            (gt(r[i], 50) and lt(r[i], 75), 10),
            (vol_spike and c[i] > o[i], 10),
        ]
        bear_checks = [
            (htf_bear, 15),
            (not st_bull, 15),
            (lt(c[i], ema_t[i]), 15),
            (lt(ema_f[i], ema_s[i]), 10),
            (lt(hist[i], 0) and lt(hist[i], hprev), 10),
            (gt(adx[i], ADX_TH) and gt(di_m[i], di_p[i]), 15),
            (lt(r[i], 50) and gt(r[i], 25), 10),
            (vol_spike and c[i] < o[i], 10),
        ]
        bull = sum(1 for ok, _ in bull_checks if ok)
        bear = sum(1 for ok, _ in bear_checks if ok)
        bull_sure = max(0, min(100, sum(w for ok, w in bull_checks if ok) - 5 * bear))
        bear_sure = max(0, min(100, sum(w for ok, w in bear_checks if ok) - 5 * bull))

        name = None
        if bull >= STRONG_TH and bear <= 2 and last_sig < 2:
            name, last_sig = "STRONG BUY", 2
        elif bull >= NORM_TH and bear <= 2 and last_sig <= 0:
            name, last_sig = "BUY", 1
        elif bear >= STRONG_TH and bull <= 2 and last_sig > -2:
            name, last_sig = "STRONG SELL", -2
        elif bear >= NORM_TH and bull <= 2 and last_sig >= 0:
            name, last_sig = "SELL", -1

        rows.append({"bull": bull, "bear": bear, "rsi": r[i], "adx": adx[i],
                     "htf": "UP" if htf_bull else "DOWN" if htf_bear else "SIDEWAYS",
                     "last_sig": last_sig, "close": c[i], "atr": atr[i]})

        # ---- Emergency exit: khule trade par nazar ----
        if trade is not None:
            sig_dir = 0 if name is None else (1 if "BUY" in name else -1)
            why = None
            if sig_dir == -trade["dir"]:
                why = f"Ulta signal aa gaya ({name})"
            elif sig_dir == 0:
                if trade["dir"] == 1:
                    if l[i] <= trade["sl"] or h[i] >= trade["tp3"]:
                        trade = None  # SL ya T3 lag gaya, trade khatam
                    elif not st_bull:
                        why = "Supertrend SELL side palat gaya"
                    elif bear >= EXIT_OPP_SCORE:
                        why = f"Bear score {bear}/8 tak badh gaya"
                else:
                    if h[i] >= trade["sl"] or l[i] <= trade["tp3"]:
                        trade = None
                    elif st_bull:
                        why = "Supertrend BUY side palat gaya"
                    elif bull >= EXIT_OPP_SCORE:
                        why = f"Bull score {bull}/8 tak badh gaya"
            if why and trade is not None:
                pnl = (c[i] - trade["entry"]) / trade["entry"] * 100 * trade["dir"]
                signals.append({"kind": "exit", "time": t[i], "trade": trade, "why": why,
                                "price": c[i], "pnl": pnl})
                trade = None

        if name and atr[i] is not None:
            d = 1.0 if "BUY" in name else -1.0
            entry = c[i]
            sl = entry - d * atr[i] * SL_MULT
            risk = abs(entry - sl)
            sig = {
                "kind": "signal", "time": t[i], "name": name, "entry": entry, "sl": sl,
                "tp1": entry + d * risk * TP1_R, "tp2": entry + d * risk * TP2_R,
                "tp3": entry + d * risk * TP3_R, "bull": bull, "bear": bear,
                "sure": bull_sure if d > 0 else bear_sure, "dir": int(d),
                "strong": name.startswith("STRONG"),
            }
            signals.append(sig)
            trade = sig
    return signals, rows, t


# ---------------- TELEGRAM ----------------
def send_telegram(text):
    if not TOKEN or not CHAT_ID:
        print("[no telegram config]\n" + text)
        return
    data = urllib.parse.urlencode({"chat_id": CHAT_ID, "text": text}).encode()
    res = http_json(f"https://api.telegram.org/bot{TOKEN}/sendMessage", data=data)
    if not res.get("ok"):
        raise RuntimeError(f"Telegram error: {res}")


def fmt_price(x):
    a = abs(x)
    if a >= 1000:
        d = 1
    elif a >= 10:
        d = 2
    elif a >= 1:
        d = 3
    elif a >= 0.01:
        d = 5
    else:
        d = 8
    return f"{x:,.{d}f}"


def fmt_time(ts, step):
    close_t = datetime.fromtimestamp(ts + step, IST)
    return close_t.strftime("%d %b, %I:%M %p IST")


def sure_label(x):
    if x >= 85:
        return "Very High"
    if x >= 70:
        return "High"
    if x >= 55:
        return "Medium"
    return "Low"


def sure_bar(x):
    n = int(round(x / 10))
    return "▰" * n + "▱" * (10 - n)


def pct(a, b):
    return f"{(b - a) / a * 100:+.2f}%"


def signal_text(symbol, s, step):
    icon = {"STRONG BUY": "🟢🟢", "BUY": "🟢", "SELL": "🔴", "STRONG SELL": "🔴🔴"}[s["name"]]
    e = s["entry"]
    return (
        f"{icon} {s['name']}  {symbol} ({TIMEFRAME})\n"
        f"Surety: {s['sure']}% ({sure_label(s['sure'])})\n{sure_bar(s['sure'])}\n\n"
        f"Entry: {fmt_price(e)}\n"
        f"Stop Loss: {fmt_price(s['sl'])} ({pct(e, s['sl'])})\n"
        f"T1: {fmt_price(s['tp1'])} ({pct(e, s['tp1'])})\n"
        f"T2: {fmt_price(s['tp2'])} ({pct(e, s['tp2'])})\n"
        f"T3: {fmt_price(s['tp3'])} ({pct(e, s['tp3'])})\n\n"
        f"Score: Bull {s['bull']}/8 | Bear {s['bear']}/8\n"
        f"Candle close: {fmt_time(s['time'], step)}\n\n"
        f"Surety signal ki taakat hai, jeet ki guarantee nahi. Hamesha SL lagao."
    )


def exit_text(symbol, ev, step):
    tr = ev["trade"]
    return (
        f"⚠️ EMERGENCY EXIT  {symbol} ({TIMEFRAME})\n\n"
        f"Aapka {tr['name']} trade ab kamzor ho gaya hai.\n"
        f"Wajah: {ev['why']}\n\n"
        f"Entry: {fmt_price(tr['entry'])}\n"
        f"Abhi: {fmt_price(ev['price'])} ({ev['pnl']:+.2f}%)\n"
        f"Stop Loss tha: {fmt_price(tr['sl'])}\n\n"
        f"SL ka wait mat karo, trade band karne ka socho.\n"
        f"Candle close: {fmt_time(ev['time'], step)}"
    )


# ---------------- STATE ----------------
def load_state():
    try:
        with open(STATE_FILE) as f:
            st = json.load(f)
    except (FileNotFoundError, json.JSONDecodeError):
        return {"timeframe": TIMEFRAME, "symbols": {}}
    if "symbols" not in st:  # purana (sirf BTC wala) format
        old = {}
        if st.get("symbol") and st.get("timeframe") == TIMEFRAME:
            old[st["symbol"]] = st.get("last_sent", 0)
        st = {"timeframe": st.get("timeframe"), "symbols": old}
    if st.get("timeframe") != TIMEFRAME:
        st = {"timeframe": TIMEFRAME, "symbols": {}}
    return st


def save_state(st):
    with open(STATE_FILE, "w") as f:
        json.dump(st, f, indent=2)


# ---------------- NEWS ----------------
def _has(text, word):
    return re.search(r"(?<![a-z0-9])" + re.escape(word) + r"(?![a-z0-9])", text) is not None


def fetch_feed(name, url):
    req = urllib.request.Request(url, headers={"User-Agent": "Mozilla/5.0 (frdx-news-bot)"})
    with urllib.request.urlopen(req, timeout=20) as r:
        root = ET.fromstring(r.read())
    items = []
    for it in root.iter("item"):
        title = (it.findtext("title") or "").strip()
        link = (it.findtext("link") or "").strip()
        guid = (it.findtext("guid") or link or title).strip()
        desc = re.sub(r"<[^>]+>", " ", html.unescape(it.findtext("description") or ""))
        try:
            pub = parsedate_to_datetime(it.findtext("pubDate") or "").timestamp()
        except (TypeError, ValueError):
            pub = None
        items.append({"source": name, "title": html.unescape(title), "link": link.split("?utm")[0],
                      "id": hashlib.sha1(guid.encode()).hexdigest()[:16], "desc": desc[:400], "pub": pub})
    return items


def analyse_news(item):
    text = (item["title"] + " " + item["desc"]).lower()
    title = item["title"].lower()
    coins = [c for c, words in COIN_WORDS.items() if c in SYMBOLS and any(_has(text, w) for w in words)]
    market = any(_has(title, w) for w in MARKET_WORDS)
    if not coins and market:
        coins = [c for c in ("BTCUSD", "ETHUSD") if c in SYMBOLS]
    if not coins:
        return None
    bull = sum(w for k, w in BULL_WORDS.items() if _has(text, k))
    bear = sum(w for k, w in BEAR_WORDS.items() if _has(text, k))
    score = bull - bear
    if abs(score) < NEWS_MIN_SCORE:
        return None
    impact = any(_has(text, w) for w in HIGH_IMPACT)
    return {"coins": coins, "score": score, "dir": 1 if score > 0 else -1, "impact": impact,
            "market": market and not any(any(_has(text, w) for w in COIN_WORDS[c]) for c in coins)}


def news_surety(a, tech):
    x = 40 + 12 * min(abs(a["score"]), 4) + (10 if a["impact"] else 0)
    if tech is not None and tech["last_sig"] != 0:
        if (tech["last_sig"] > 0) == (a["dir"] > 0):
            x += 15
        else:
            x = min(x - 20, 60)  # chart ulta ho to surety kam
    return max(5, min(95, x))


def news_text(item, a):
    side = "🟢 LONG side (Bullish)" if a["dir"] > 0 else "🔴 SHORT side (Bearish)"
    lines = [f"📰 NEWS ALERT  {', '.join(a['coins'])}" + ("  (poora market)" if a["market"] else ""),
             f"Jhukav: {side}", ""]
    for c in a["coins"]:
        tech = LAST_TECH.get(c)
        su = news_surety(a, tech)
        lines.append(f"{c}  News Surety: {su}% ({sure_label(su)})")
        lines.append(sure_bar(su))
        if tech is not None:
            chart = SIG_NAMES[tech["last_sig"]]
            if tech["last_sig"] == 0:
                match = "chart abhi neutral"
            elif (tech["last_sig"] > 0) == (a["dir"] > 0):
                match = "✅ news aur chart same side"
            else:
                match = "❌ chart ulta hai, wait karo"
            lines.append(f"Chart: {chart} (Bull {tech['bull']}/8, Bear {tech['bear']}/8), {match}")
            if tech.get("atr"):
                e, d = tech["close"], a["dir"]
                sl = e - d * tech["atr"] * SL_MULT
                risk = abs(e - sl)
                lines.append(f"Entry (approx): {fmt_price(e)}")
                lines.append(f"Stop Loss: {fmt_price(sl)} ({pct(e, sl)})")
                for k, rr in (("T1", TP1_R), ("T2", TP2_R), ("T3", TP3_R)):
                    tp = e + d * risk * rr
                    lines.append(f"{k}: {fmt_price(tp)} ({pct(e, tp)})")
        lines.append("")
    age = ""
    if item["pub"]:
        age = f" · {int((time.time() - item['pub']) // 60)} min pehle"
    lines += [item["title"], f"{item['source']}{age}", item["link"], "",
              "Entry pichli candle ka close hai, trade se pehle abhi ka price dekh lo. Hamesha SL lagao.",
              "Jhukav headline ke shabdon se nikala hai. Trade tabhi socho jab chart signal bhi same side ho."]
    return "\n".join(lines)


def news_once():
    state = load_state()
    first = "news_seen" not in state
    seen = state.get("news_seen", [])
    seen_set = set(seen)
    now = time.time()
    fresh = []
    for name, url in NEWS_FEEDS:
        try:
            items = fetch_feed(name, url)
        except Exception as e:
            print("News feed error:", name, e)
            continue
        for it in items:
            if it["id"] in seen_set:
                continue
            seen.append(it["id"])
            seen_set.add(it["id"])
            if first or (it["pub"] and now - it["pub"] > NEWS_MAX_AGE_MIN * 60):
                continue
            a = analyse_news(it)
            if a:
                fresh.append((it, a))
    fresh.sort(key=lambda x: (-int(x[1]["impact"]), -abs(x[1]["score"])))
    for it, a in fresh[:NEWS_MAX_PER_CHECK]:
        send_telegram(news_text(it, a))
        print("Sent NEWS:", a["coins"], a["score"], it["title"][:80])
    state["news_seen"] = seen[-600:]
    save_state(state)
    if first:
        print("News: pehli baar, purani news yaad kar li, ab se nayi aayengi.")


# ---------------- MAIN ----------------
SIG_NAMES = {2: "STRONG BUY", 1: "BUY", -1: "SELL", -2: "STRONG SELL", 0: "WAIT"}


def check_symbol(symbol, state, step):
    """Ek coin check karo. Naya coin ho to uski current halat lautao (welcome msg ke liye)."""
    ltf = fetch_candles(symbol, TIMEFRAME, LTF_BARS)
    htf = fetch_candles(symbol, HTF, HTF_BARS)
    signals, rows, times = compute(ltf, htf)
    last_t = times[-1]
    syms = state["symbols"]
    LAST_TECH[symbol] = rows[-1]

    if symbol not in syms:  # pehli baar: purane signal mat bhejo, bas yaad rakho
        syms[symbol] = last_t
        r = rows[-1]
        return f"{symbol}: {SIG_NAMES[r['last_sig']]} (Bull {r['bull']}/8, Bear {r['bear']}/8, HTF {r['htf']})"

    oldest_ok = last_t - (MAX_LOOKBACK_BARS - 1) * step
    new = [s for s in signals if s["time"] > syms[symbol] and s["time"] >= oldest_ok]
    sent = 0
    for s in new:
        if s["kind"] == "signal" and s["strong"]:
            send_telegram(signal_text(symbol, s, step))
            print("Sent:", symbol, s["name"], f"{s['sure']}%", s["time"])
            sent += 1
        elif s["kind"] == "exit" and s["trade"]["strong"]:
            send_telegram(exit_text(symbol, s, step))
            print("Sent EXIT:", symbol, s["why"], s["time"])
            sent += 1
        else:
            print("Skip (normal):", symbol, s.get("name") or s.get("why"), s["time"])
        syms[symbol] = s["time"]
        save_state(state)
    if not sent:
        r = rows[-1]
        print(f"{symbol}: no new signal. Bull {r['bull']}/8 Bear {r['bear']}/8, candle {fmt_time(last_t, step)}")
    return None


def run_once():
    step = RES_SEC[TIMEFRAME]
    state = load_state()
    before = json.dumps(state, sort_keys=True)
    added, errors = [], []
    for symbol in SYMBOLS:
        try:
            info = check_symbol(symbol, state, step)
            if info:
                added.append(info)
        except Exception as e:  # ek coin fail ho to baaki chalte rahein
            errors.append(f"{symbol}: {e}")
            print("Error", symbol, e)

    if added:
        send_telegram(
            f"✅ FRDX Crypto bot: {len(added)} coin track hone lage ({TIMEFRAME}, HTF {HTF})\n\n"
            + "\n".join(added)
            + "\n\nAb inke har naye signal yahin aayenge."
        )
    if json.dumps(state, sort_keys=True) != before:
        save_state(state)
    if errors and len(errors) == len(SYMBOLS):
        raise RuntimeError("Saare coins fail: " + " | ".join(errors))


def main():
    if os.environ.get("TEST") == "1":
        send_telegram("🔔 Test message: FRDX Crypto bot Telegram se jud gaya hai.")
        return
    loop_min = os.environ.get("LOOP_MINUTES")
    if os.environ.get("LOOP") == "1" or loop_min:
        step = RES_SEC[TIMEFRAME]
        deadline = time.time() + float(loop_min) * 60 if loop_min else None
        next_candle = 0
        while True:
            if time.time() >= next_candle:
                try:
                    run_once()
                except Exception as e:  # net chala jaye to bhi loop chalta rahe
                    print("Error:", e)
                next_candle = (int(time.time()) // step + 1) * step + 20  # candle close ke 20 sec baad
            try:
                news_once()
            except Exception as e:
                print("News error:", e)
            now = time.time()
            wake = min(next_candle, now + NEWS_EVERY_SEC)
            if deadline and wake > deadline:
                print("Loop time pura, agla run chalega.")
                break
            time.sleep(max(5, wake - now))
    else:
        run_once()
        try:
            news_once()
        except Exception as e:
            print("News error:", e)


if __name__ == "__main__":
    main()
