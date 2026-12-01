# Verification Suite Guide

This folder contains the standalone 100% pure-standard-library Python verification suite for:

> *Prescribed-Block Short-Interval Smooth Piatetski–Shapiro and Fractional-Power Prime Goldbach*

## Requirements

- **Python 3.10+** (100% pure standard library only — zero third-party packages, zero `PIL`/`numpy`/`scipy`; runs cleanly under `python -I`).
- **Lean 4.36.0** (`lean` on `PATH`) for live kernel verification of `../lean/PrescribedBlockSmoothPiatetskiShapiroGoldbach.lean`.
- Optional network access for live Crossref DOI verification of every peer-reviewed entry in `../paper/refs.bib` (pass `--offline` to skip network queries while keeping all local algebraic, numerical, high-precision `Decimal`, static, zero-PII, and Lean 4 checks active).

## Running Verification

From the repository root:

```bash
python -I python/verify_prescribed_block_smooth_piatetski_shapiro_goldbach.py
```

Or run the Lean 4 kernel certificate directly:

```bash
lean lean/PrescribedBlockSmoothPiatetskiShapiroGoldbach.lean
```

## Scope and Checks Performed

All checks below verify finite algebraic identities, bounded numerical instances, 50-digit `Decimal` inequality margins in `paper/main.tex`, static integrity, and the finite Lean 4.36.0 kernel certificate. They complement—and do not replace—the infinite analytic proofs in `paper/main.tex`.

1. **Asymptotic vs. Sieve-Lower-Bound Threshold Split & Classical Barrier Breakthrough (R1)**: Verifies Piatetski–Shapiro prime counts $\pi_c(H)$ vs. $H^{1/c}/\log H$ across all 5 landmark exponents (`1.05`, `1.10`, `755/662`, `2817/2426`, `243/205`) up to $H = 10^5$, confirms Parseval $L^2$ scaling $\sum_{p \le H, p \in \mathcal{P}_c} (\log p)^2 \asymp H^{1/c} \log H$, and certifies strict dominance over Balog–Friedlander (`1.05`) and Kumchev (`1.06`).
2. **Vaaler Sawtooth Inverse-Floor Detector & Zero Congruence Distortion (R2)**: Certifies the exact inverse-floor identity $\mathbf{1}_{m = \lfloor n^c \rfloor} = \lfloor -m^\gamma \rfloor - \lfloor -(m+1)^\gamma \rfloor$ ($\gamma = 1/c$) across $m \in [1, 20000]$ with zero mismatches, checks non-vanishing Vaaler phase curvature $\gamma(1-\gamma) > 0$, and confirms `50/50` mod-3 and mod-4 equidistribution (`0.5062` / `0.5086` at $c = 755/662$, $H = 10^5$) with zero singular-series distortion.
3. **Exact Linear-in-$c$ Short-Interval Exponent Law & Sub-$\sqrt{X}$ Boundary (R3)**: Certifies $\eta_{\min}^{\mathrm{bin}}(c) = c(1 - \theta + \frac{2}{v}) = 0.45 c < \frac{1}{2} \iff c < \frac{10}{9} = 1.11111$ and $\eta_{\min}^{\mathrm{tern}}(c) = c(\frac{1}{2} + \frac{1}{v}) = 0.60 c \le 0.71122 < 1$ across the entire Rivat–Wu range $c < \frac{243}{205}$.
4. **Zero-Saddle-Shift VK Parseval Closure & Unweighted Siegel $p_{\mathrm{clear}} = 3$ (R4)**: Verifies unshifted VK Parseval margins (`75.70x` at $\log X = 10^{12}$, `652.08x` at $\log X = 10^{18}$), complete multiplicativity of $\mathbf{1}_{P^+(s)\le y}$ on $10{,}000$ pairs vs. non-multiplicativity of $\mathcal{P}_c$, unweighted unit-mean singular factors and Siegel clearance at $p_{\mathrm{clear}} = 3$, and `90` brute-force binary + ternary character-sum cases across $\alpha \in \{0.85, 0.95, 0.99\}$ and $p \in \{3, 5, 7, 11, 13\}$ (including $p \mid N$) with `max_ratio = 1.000000`.
5. **High-Precision 50-Digit `Decimal` Manuscript Audit**: Independently audits 16 numerical constants, landmark rational fractions, exponents, and inequalities in `paper/main.tex` using 50-digit `decimal.Decimal` arithmetic.
6. **Static LaTeX, BibTeX, Live Crossref & Split-Literal Zero-PII Audit**: Verifies `0` undefined refs/cites, `0` unused bib keys, balanced environments, synced citation count (`70`), `100%` live Crossref `200 OK` peer-reviewed DOIs (`0` preprints in `paper/refs.bib`), and `0` raw PII hits across all 9 package files.
7. **Live Lean 4.36.0 Literally Zero-Axiom Kernel Check**: Compiles `lean/PrescribedBlockSmoothPiatetskiShapiroGoldbach.lean` in `< 15s` and verifies `EXIT=0`, 8/8 theorems, zero forbidden tokens (including `omega`, `rw`, `simp`, `sorry`, `native_decide`, `import`), and literally `does not depend on any axioms` on every theorem.
