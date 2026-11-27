# Paper 141: Centered Falling-Factorial Bounds, the Quadratic Overshoot Barrier, Constructive Pell–Lucas Classification, Residue Monotonicity, and Pellian Uniqueness for Repeated Entries in Pascal's Triangle

**Author:** Lluis Eriksson (ORCID: 0009-0006-7494-9040)
**Date:** November 27, 2026
**License:** MIT (code & formalization) / CC-BY-4.0 (manuscript)

## Overview

This repository contains the manuscript, constructive Lean 4.36.0 formalization, AST-audited zero-float exact-rational verifier, adversarial test suite, and publication figures extending Leshem and Sayag (*On the Density of Repeated Entries in Pascal's Triangle*, `arXiv:2611.34736v1`):

1. **Centered Falling-Factorial Sandwich, Halved Cutoff, & Quadratic Overshoot Barrier:** Proves $u^k - \frac{k(k^2-1)}{24}u^{k-2} \le (n)_k \le u^k$, halves Lemma 2.1's cutoff to $K_{\max}(x) \le \frac{1}{2}\log_2 x + \log_2(\log_2 x + 2)$ ($x \ge 6$), and proves an unconditional quadratic overshoot $S_{K_{\max}}(x) - A_1(x) \ge \frac{K_{\max}(K_{\max}+1)}{2} - 1 = \Omega((\log x)^2)$ cured by the $-\frac{3k}{2}$ shift.
2. **Constructive Pell–Lucas Classification & Zero-Gap Pinning of $\mathcal{F}$:** Elementary descent on $X^2 - 5Y^2 = -4$ classifies all adjacent collisions $\binom{n}{k} = \binom{n-1}{k+1}$, simplifies Proposition A.1's constant to $c = \frac{\varphi^4\log\varphi}{\sqrt{5}}$, and pins $\#(\mathcal{F}\cap[1,x])$ to two consecutive integers for all $x \ge 3003$.
3. **Multiplicity-Parity Dichotomy, Critical $s = \frac{1}{2}$ Law, & Zero-Stirling Residue Monotonicity:** Proves $N(a) = 2M(a) + 2 - \mathbf{1}_C(a)$ (generalizing Lemma 3.5 to all $H \ge 1$), $\sum_{a\in E_1, a\le X} a^{-1/2} = \frac{1}{\sqrt{2}}\log X + C_{1/2} + O(X^{-1/6})$, and $r_k > r_{k+1} > 1/e$ with $\lim r_k = 1/e$ via zero-Stirling telescoping.
4. **Constructive Pellian $O(\log x)$ Bound for $I_{2,4}(x)$, Polynomial-Square Uniqueness of $(2,4)$, & Ratio-Block Laws:** Proves $I_{2,4}(x) \le \max\{0, \lfloor \frac{\log(\sqrt{8x+1}/c_+)}{\log(2+\sqrt{3})}\rfloor - 2\}$ ($c_+ = \frac{1+1/\sqrt{3}}{2}$) and $I_{2,4}(x) \le \max\{0, \lfloor \log_3\sqrt{8x+1}\rfloor - 2\}$, rules out $(v)_{2m} = P_m(v)^2 + C$ for all $m \ge 3$, and proves $E_1 \in U(g_{1/2})$ ($O(n^{-1/3})$) and $\mathcal{F} \in U(c_0)$.

## Reproducibility & Verification

```bash
# 1. Constructive Lean 4.36.0 formalization (20 theorems, 0 sorry, 0 Classical.choice, 0 warnings)
lean -DwarningAsError=true lean/PascalDensityBarriers.lean

# 2. Zero-float AST-audited exact-rational verifier (16/16 SHA-256 certificates)
python verification/verify_pascal_barriers.py
# Expected Manifest SHA-256: edbc1dab8c6e33fe5eed385b199f1c30755ea044ec573b6daa190a9849eb6747

# 3. Adversarial test suite (56 tests)
pytest -q tests/test_adversarial.py

# 4. Regenerate figures & compile PDF
python scripts/generate_figures.py
tectonic paper/main.tex
```
