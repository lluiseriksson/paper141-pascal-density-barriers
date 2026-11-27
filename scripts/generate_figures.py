"""Generate 3 publication-grade 300-DPI figures for Paper 141:
Centered Falling-Factorial Bounds, Quadratic Overshoot Barrier,
Pell-Lucas Classification, Residue Monotonicity, and Pellian Uniqueness.
"""
from __future__ import annotations

import math
from pathlib import Path

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np

ROOT = Path(__file__).resolve().parent.parent
FIG_DIR = ROOT / "figures"
FIG_DIR.mkdir(exist_ok=True)

plt.rcParams.update({
    "font.family": "serif",
    "font.size": 10,
    "axes.titlesize": 11,
    "axes.labelsize": 10,
    "legend.fontsize": 7.5,
    "xtick.labelsize": 9,
    "ytick.labelsize": 9,
    "axes.grid": True,
    "grid.alpha": 0.25,
    "axes.spines.top": False,
    "axes.spines.right": False,
})


def make_fig1() -> None:
    """Quadratic Overshoot Barrier of Theorem 1.2(1) vs Bias-Corrected Expansion & Cutoff Halving."""
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(11.2, 4.3), dpi=300)

    exps = np.array([6, 9, 12, 15, 18])
    unshifted_err = []
    min_quad_lb = []
    shifted_err = []
    kmax_list = []
    naive_log2 = []

    for e in exps:
        x = 10 ** int(e)
        k_max = 2
        while math.comb(2 * (k_max + 1), k_max + 1) <= x:
            k_max += 1
        kmax_list.append(k_max)
        naive_log2.append(int(math.floor(math.log2(x))))
        p2 = 0
        s_un = 0.0
        s_sh = 0.0
        for k in range(2, k_max + 1):
            # Exact max n >= 2k with C(n,k) <= x
            lo, hi = 2 * k, int((math.factorial(k) * x) ** (1.0 / k)) + 2 * k + 5
            while lo < hi:
                mid = (lo + hi + 1) // 2
                if math.comb(mid, k) <= x:
                    lo = mid
                else:
                    hi = mid - 1
            p2 += (lo - 2 * k + 1)
            term = (math.factorial(k) * float(x)) ** (1.0 / k)
            s_un += term
            s_sh += term - 1.5 * k
        unshifted_err.append(s_un - p2)
        min_quad_lb.append(k_max * (k_max + 1) / 2.0 - 1.0)
        shifted_err.append(abs(s_sh - p2))

    ax1.plot(exps, unshifted_err, "o-", color="#dc3545", linewidth=2.2, markersize=6.5,
             label=r"Unshifted sum overshoot $S_{K_{\max}}(x) - P_2(x)$")
    ax1.plot(exps, min_quad_lb, "s--", color="#fd7e14", linewidth=1.9, markersize=5.5,
             label=r"Proven quadratic lower bound $\frac{K_{\max}(K_{\max}+1)}{2} - 1$")
    ax1.plot(exps, shifted_err, "D-", color="#198754", linewidth=2.2, markersize=6.0,
             label=r"Bias-corrected $|S^{\mathrm{corr}}_{K_{\max}}(x) - P_2(x)|$ (shift $-\frac{3k}{2}$)")
    ax1.set_xticks(exps)
    ax1.set_xticklabels([rf"$10^{{{e}}}$" for e in exps])
    ax1.set_ylim(-25, 820)
    ax1.set_xlabel(r"Threshold $x$")
    ax1.set_ylabel(r"Absolute error against exact $P_2(x)$")
    ax1.set_title(r"(a) Quadratic Overshoot Barrier & $-\frac{3k}{2}$ Cure")
    ax1.legend(loc="upper left", frameon=True, framealpha=0.95, fontsize=7.2)

    ax2.plot(exps, naive_log2, "s--", color="#dc3545", linewidth=2.0, markersize=6,
             label="Leshem\u2013Sayag Lemma 2.1 cutoff " + r"$\lfloor \log_2 x \rfloor$")
    ax2.plot(exps, kmax_list, "o-", color="#198754", linewidth=2.3, markersize=6.5,
             label=r"Exact sharp cutoff $K_{\max}(x)$ ($\leq \frac{1}{2}\log_2 x + \log_2(\log_2 x + 2)$)")
    ax2.fill_between(exps, kmax_list, naive_log2, color="#d1e7dd", alpha=0.55)
    ax2.set_xticks(exps)
    ax2.set_xticklabels([rf"$10^{{{e}}}$" for e in exps])
    ax2.set_ylim(0, 68)
    ax2.set_xlabel(r"Threshold $x$")
    ax2.set_ylabel(r"Active diagonal index cutoff $K$")
    ax2.set_title(r"(b) $> 2\times$ Sharpening of Lemma 2.1 Summation Cutoff")
    ax2.legend(loc="upper left", frameon=True, framealpha=0.95, fontsize=7.3)

    fig.tight_layout()
    fig.savefig(FIG_DIR / "fig1_overshoot_barrier_and_cutoff.png", dpi=300, bbox_inches="tight")
    plt.close(fig)


def make_fig2() -> None:
    """Zero-Gap Pinning of Lind-Singmaster Family F & Strict Pole Residue Monotonicity r_k -> 1/e."""
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(11.2, 4.3), dpi=300)

    # Left panel: Pinning residual i - (log log b_i - log c) / (4 log phi) for i = 1..6
    phi = (1.0 + math.sqrt(5.0)) / 2.0
    c_const = (phi ** 4) * math.log(phi) / math.sqrt(5.0)
    F = [0, 1]
    for _ in range(30):
        F.append(F[-1] + F[-2])
    is_arr = np.arange(1, 7)
    residuals = []
    for i in is_arr:
        n_i = F[2 * int(i) + 2] * F[2 * int(i) + 3]
        k_i = F[2 * int(i)] * F[2 * int(i) + 3]
        log_b = math.lgamma(n_i + 1) - math.lgamma(k_i + 1) - math.lgamma(n_i - k_i + 1)
        pred = (math.log(log_b) - math.log(c_const)) / (4.0 * math.log(phi))
        residuals.append(float(i) - pred)

    ax1.plot(is_arr, residuals, "o-", color="#0d6efd", linewidth=2.2, markersize=6.5,
             label=r"Exact residual $i - \frac{\log\log b_i - \log c}{4\log\varphi}$")
    ax1.axhline(0.0, color="#198754", linestyle="--", linewidth=1.4, label=r"Lower envelope $0$ (approached from above)")
    ax1.axhline(0.21, color="#dc3545", linestyle=":", linewidth=1.5, label=r"Universal upper bound $0.21$ ($\forall i \geq 1$)")
    ax1.set_xticks(is_arr)
    ax1.set_ylim(-0.02, 0.25)
    ax1.set_xlabel("Lind\u2013Singmaster family index " + r"$i$ ($b_1 = 3003$, $b_2 \approx 6.1\times 10^{28}$)")
    ax1.set_ylabel(r"Pinning residual")
    ax1.set_title(r"(a) Exponential Zero-Gap Pinning of $\mathcal{F}$ (Thm. 3.1)")
    ax1.legend(loc="upper right", frameon=True, framealpha=0.95, fontsize=7.3)

    # Right panel: Strict monotonicity of pole residues r_k = (k!)^{1/k} / k -> 1/e
    ks = np.arange(2, 21)
    rks = [math.exp(math.lgamma(int(k) + 1) / float(k)) / float(k) for k in ks]
    inv_e = 1.0 / math.e

    ax2.plot(ks, rks, "o-", color="#6f42c1", linewidth=2.2, markersize=5.5,
             label=r"Pole residue $r_k = \operatorname{Res}_{s=1/k} D_1(s) = \frac{(k!)^{1/k}}{k}$")
    ax2.axhline(inv_e, color="#dc3545", linestyle="--", linewidth=1.7,
                label=rf"Uniform lower limit $1/e \approx {inv_e:.4f}$ (Thm. 4.1)")
    ax2.fill_between(ks, inv_e, rks, color="#e9d8fd", alpha=0.55)
    ax2.set_xticks(np.arange(2, 21, 2))
    ax2.set_ylim(0.32, 0.76)
    ax2.set_xlabel(r"Pole index $k$ (simple pole at $s = 1/k$)")
    ax2.set_ylabel(r"Residue $r_k$")
    ax2.set_title(r"(b) Strict Monotonicity $r_k > r_{k+1} > 1/e$ (Zero-Stirling Proof)")
    ax2.legend(loc="upper right", frameon=True, framealpha=0.95, fontsize=7.4)

    fig.tight_layout()
    fig.savefig(FIG_DIR / "fig2_pinning_and_residue_monotonicity.png", dpi=300, bbox_inches="tight")
    plt.close(fig)


def make_fig3() -> None:
    """Pellian O(log x) Bound on I_{2,4}(x) vs Bombieri-Pila & Ratio-Block Convergence of E_1."""
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(11.2, 4.3), dpi=300)

    # Left panel: Pellian O(log x) bound vs Bombieri-Pila x^(1/8) across log10(x) in [8, 40]
    exps = np.linspace(8, 40, 200)
    bp_curve = 10.0 ** (exps / 8.0)
    c_plus = (1.0 + 1.0 / math.sqrt(3.0)) / 2.0
    pell_curve = np.floor((0.5 * exps * math.log(10.0) + 0.5 * math.log(8.0) - math.log(c_plus)) / math.log(2.0 + math.sqrt(3.0))) - 2.0

    ax1.semilogy(exps, bp_curve, "--", color="#dc3545", linewidth=2.1,
                 label="Bombieri\u2013Pila scale " + r"$x^{1/8}$" + " (Leshem\u2013Sayag Prop. 3.2)")
    ax1.semilogy(exps, pell_curve, "-", color="#198754", linewidth=2.3,
                 label=r"Constructive Pell bound $\lfloor \log_{2+\sqrt{3}}(\sqrt{8x+1}/c_+) \rfloor - 2$ (Thm. 5.1)")
    ax1.set_xlabel(r"$\log_{10} x$")
    ax1.set_ylabel(r"Upper bound on $I_{2,4}(x)$ (log scale)")
    ax1.set_title("(a) Exponential Improvement Over Bombieri\u2013Pila for " + r"$I_{2,4}(x)$")
    ax1.legend(loc="upper left", frameon=True, framealpha=0.95, fontsize=7.2)

    # Right panel: Ratio-block empirical CDF of E_1 (up to 50,000) vs g_{1/2}(t) = sqrt(t)
    seen = set()
    lim = 50000
    k = 2
    while math.comb(2 * k, k) <= lim:
        n = 2 * k
        while True:
            val = math.comb(n, k)
            if val > lim:
                break
            seen.add(val)
            n += 1
        k += 1
    e1 = np.array(sorted(seen), dtype=float)
    ratios = e1 / e1[-1]
    ts = np.linspace(0.0, 1.0, 200)
    emp = [np.mean(ratios < t) for t in ts]

    ax2.plot(ts, np.sqrt(ts), "--", color="#dc3545", linewidth=2.0,
             label=r"Theoretical limit $g_{1/2}(t) = \sqrt{t}$ ($E_1 \in U(g_{1/2})$)")
    ax2.plot(ts, emp, "-", color="#0d6efd", linewidth=2.1,
             label=rf"Empirical ratio-block CDF of $E_1 \cap [1, 5\times 10^4]$ ($n={len(e1)}$)")
    ax2.set_xlim(0.0, 1.0)
    ax2.set_ylim(0.0, 1.05)
    ax2.set_xlabel(r"Ratio threshold $t \in [0, 1]$")
    ax2.set_ylabel(r"Proportion $\frac{1}{n}\#\{j \leq n : a_j / a_n < t\}$")
    ax2.set_title(r"(b) Unconditional Ratio-Block Law $E_1 \in U(g_{1/2})$ (Thm. 5.1)")
    ax2.legend(loc="lower right", frameon=True, framealpha=0.95, fontsize=7.3)

    fig.tight_layout()
    fig.savefig(FIG_DIR / "fig3_pellian_I24_and_ratio_blocks.png", dpi=300, bbox_inches="tight")
    plt.close(fig)


if __name__ == "__main__":
    make_fig1()
    make_fig2()
    make_fig3()
    print("GENERATED_3_FIGURES_PAPER141")
