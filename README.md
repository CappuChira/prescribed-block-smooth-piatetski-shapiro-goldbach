# Prescribed-Block Short-Interval Smooth Piatetski–Shapiro and Fractional-Power Prime Goldbach

Self-contained ArXiv manuscript, 100% pure-standard-library Python verification suite, and standalone zero-axiom Lean 4.36.0 kernel certificate establishing unconditional **prescribed-block short-interval asymptotics and Harman-sieve lower bounds** for smooth binary Goldbach representations
$$N = p + s \qquad \bigl(p \le H = X^\eta,\; p \in \mathcal{P}_c := \{\lfloor n^c \rfloor : n \in \mathbb{N}\} \cap \mathbb{P},\; s \in \mathcal{S}(X, y)\bigr)$$
over connected macroscopic blocks $N \in [X, X + X^\theta]$, together with **pointwise short-interval ternary representations** $N = p_1 + p_2 + s$ ($p_1, p_2 \le N^\eta$, $p_1, p_2 \in \mathcal{P}_c$) valid for *every* sufficiently large integer $N$ (zero exceptional set), uniformly across the Vinogradov–Korobov smoothness range $\exp(C_0(\log X)^{2/3}(\log\log X)^{4/3}) \le y \le 2X$.

**Zero unrefereed dependencies**: every analytic input in `paper/refs.bib` is strictly peer-reviewed (100% live Crossref `200 OK` journal/book DOIs, zero preprints in `paper/refs.bib`).

## Main Theorems

1. **Asymptotic vs. Sieve-Lower-Bound Threshold Split & Ternary Barrier Breakthrough (Theorem 1.1 & Section 2)**:
   - Rigorously separates the unconditional **asymptotic** Piatetski–Shapiro prime-number-theorem and major-arc arithmetic-progression regime ($1 < c < \frac{755}{662} \approx 1.14048$ via Heath-Brown 1983, and $1 < c < \frac{2817}{2426} \approx 1.16117$ via Rivat–Sargos 2001) from the **Harman-sieve lower-bound** regime ($1 < c < \frac{243}{205} \approx 1.18537$ via Rivat–Wu 2001, where a pointwise sieve minorant $\rho^-(p) \le \mathbf{1}_{\mathbb{P}}(p)$ yields unconditional positive-proportion lower bounds without claiming an asymptotic formula).
   - Proves that smooth-Goldbach Parseval decoupling removes minor-arc $L^\infty$ bounds on the Piatetski–Shapiro prime exponential sum $S_c(H; \alpha)$ (requiring only the trivial $L^2$ norm $\ll H^{1/(2c)}(\log H)^{O(1)}$ against the smooth minor-arc $L^\infty$ saving), **smashing the classical Balog–Friedlander (`1.05`) and Kumchev (`1.06`) ternary Piatetski–Shapiro Goldbach barriers** all the way to $\frac{2817}{2426}$ (asymptotic) and $\frac{243}{205}$ (Harman-sieve positivity).

2. **Vaaler Sawtooth Harmonic Decoupling & Zero Congruence Distortion (Theorem 1.2 & Section 3)**:
   - Expands the exact fractional-power prime detector $\mathbf{1}_{p = \lfloor n^c \rfloor} = \lfloor -p^\gamma \rfloor - \lfloor -(p+1)^\gamma \rfloor$ ($\gamma := 1/c \in (0, 1)$) into Vaaler extremal trigonometric harmonics $e(h p^\gamma)$ ($1 \le |h| \le H^{1 - \gamma + \varepsilon}$).
   - Proves that non-vanishing phase curvature $\frac{d^2}{dp^2}(h p^\gamma) = \gamma(\gamma - 1) h p^{\gamma - 2} \asymp |h| H^{\gamma - 2}$ decouples cleanly from major-arc rationals $a/q$ ($q \le Q_0 = \exp(c_1\sqrt{\log X}) = H^{o(1)}$) via van der Corput / Heath-Brown / Sargos exponential pairs, leaving the unweighted smooth singular series $\mathfrak{S}_y(N; \alpha_1)$ **100% invariant** with zero congruence lock (verified across all 5 landmark exponents up to $H = 10^5$: e.g. at $c = 755/662$, `2,275` PS primes with `emp/theory = 1.0816`, `mod4 = 0.5062`, `mod3 = 0.5086`).

3. **Exact Linear-in-$c$ Short-Interval Exponent Law & Sub-$\sqrt{X}$ Boundary (Theorem 1.3 & Section 4)**:
   - Proves and certifies the exact shifted short-interval exponent windows induced by polynomial thinning $\delta_{\mathrm{PS}}(c) = 1 - \frac{1}{c}$:
     - **Prescribed-block binary**: $\eta > c\bigl(1 - \theta + \frac{2}{v}\bigr)$ ($\eta_{\min}^{\mathrm{bin}}(c) = 0.45 c$ at $\theta = \frac{3}{4}, v = 10$), remaining **strictly sub-$\sqrt{X}$** ($\eta < \frac{1}{2}$) across the entire range $1 < c < \frac{10}{9} \approx 1.11111$ (e.g. `0.4725` at $c = 1.05$, `0.4950` at $c = 1.10$).
     - **Pointwise ternary**: $\eta > c\bigl(\frac{1}{2} + \frac{1}{v}\bigr)$ ($\eta_{\min}^{\mathrm{tern}}(c) = 0.60 c$ at $v = 10$), remaining strictly below $0.72$ across the entire Rivat–Wu range (`0.6843` at $c = 755/662$, `0.6967` at $c = 2817/2426$, `0.7112` at $c = 243/205$).

4. **Zero-Saddle-Shift VK Parseval Closure & Unweighted Siegel $p_{\mathrm{clear}} = 3$ (Theorem 1.4, Proposition 5.1 & Section 5)**:
   - Establishes that placing $p = \lfloor n^c \rfloor$ strictly on the full initial prime channel $[1, H]$ keeps $\mathbf{1}_{P^+(s)\le y}$ completely multiplicative and leaves the Hildebrand–Tenenbaum smooth saddle $\alpha_1(X, y)$ completely unshifted, preserving the full **`75.70x`** Vinogradov–Korobov Parseval margin at $\log X = 10^{12}$ and **`652.08x`** at $\log X = 10^{18}$.
   - Proves unconditional unweighted smooth local Siegel clearance at **$p_{\mathrm{clear}} = 3$** ($B_{\mathrm{unw}}(3; \alpha) = \frac{3(3^{1-\alpha}-1)}{4} < \frac{1}{2}$ for every $\alpha > 1 - \frac{\log(5/3)}{\log 3} \approx 0.53503$, contrasted against ultra-smooth $K = 2$ clearing at $p = 5$), verified across `90` brute-force binary and ternary character-sum cases (including $p \mid N$) with `max_ratio = 1.000000`.

## Strict Scope Separation: Machine Checks vs. Analytic Proofs

| Layer | Exact Scope Checked / Proved | Explicitly Outside Scope |
| :--- | :--- | :--- |
| **`lean/PrescribedBlockSmoothPiatetskiShapiroGoldbach.lean`** | Standalone Lean 4.36.0 (`0` imports, `0` Mathlib, `0` `sorry`, `0` `omega`/`rw`/`simp`, literally `[]` zero axioms on all 8 theorems): certifies exact rational ordering of all Piatetski–Shapiro landmark thresholds (`21/20 < 53/50 < 10/9 < 755/662 < 2817/2426 < 243/205`) and classical barrier gains over Balog–Friedlander (`1.05`) and Kumchev (`1.06`); exact integer Piatetski–Shapiro inverse-floor detector equivalence $\lfloor n^c \rfloor = m \iff m^q \le n^p < (m+1)^q$ for rational exponents $c = p/q$ (`c = 6/5`, `c = 8/7`) across $[1, 300]$ and curvature non-vanishing $\gamma(1-\gamma) > 0$; exact linear-in-$c$ binary ($\eta_{\min}^{\mathrm{bin}} = 0.45 c$) and ternary ($\eta_{\min}^{\mathrm{tern}} = 0.60 c$) short-interval exponent laws, exact sub-$\sqrt{X}$ boundary $c = 10/9$, and Rivat–Wu ternary bound `< 0.72`; zero-saddle-shift VK Parseval margins (`> 75.69x` at $10^{12}$, `> 652.07x` at $10^{18}$); unweighted smooth unit-mean singular factors and Siegel clearance $B_{\mathrm{unw}}(3; \alpha) < \frac{1}{2}$ at $p_{\mathrm{clear}} = 3$ (with exact critical ratio $u_{\mathrm{crit}}(3) = 5/3$); complete multiplicativity of $\mathbf{1}_{P^+(s)\le y}$ across $576$ pairs vs. non-multiplicativity of $\mathcal{P}_c$ (e.g. $2, 3 \in \{\lfloor n^{8/7} \rfloor\}$ vs. $6$ or $5, 7 \in \{\lfloor n^{6/5} \rfloor\}$ vs. $35$); exact finite mod-3/mod-4 balance witnesses; and finite Piatetski–Shapiro (`c = 8/7` and `c = 6/5`) smooth binary and ternary Goldbach positivity across bounded intervals. | Does **not** formalize infinite asymptotics ($X, N \to \infty$), Vaaler Fourier approximation error terms, van der Corput / Heath-Brown / Rivat–Sargos exponential-sum bounds, Harman-sieve decompositions, Hildebrand–Tenenbaum saddle asymptotics, Guth–Maynard large-value bounds, or circle-method integrals. |
| **`python/verify_prescribed_block_smooth_piatetski_shapiro_goldbach.py`** | 100% pure-stdlib (`python -I`, zero third-party packages, zero `PIL`): verifies PS prime counts, `emp/theory` ratios, and `50/50` mod-3/mod-4 balance across all 5 landmark exponents (`1.05`, `1.10`, `755/662`, `2817/2426`, `243/205`) up to $H = 10^5$; verifies the exact Vaaler inverse-floor detector identity $\mathbf{1}_{m = \lfloor n^c \rfloor} = \lfloor -m^\gamma \rfloor - \lfloor -(m+1)^\gamma \rfloor$ with zero mismatches across $m \in [1, 20000]$ and verifies Vaaler sawtooth Fourier approximation convergence & zero singular-series distortion; verifies exact linear-in-$c$ short-interval thresholds ($\eta_{\min}^{\mathrm{bin}} = 0.45c < 1/2 \iff c < 10/9$, $\eta_{\min}^{\mathrm{tern}} = 0.60c \le 0.7112$); verifies unshifted VK margins (`75.70x` at $10^{12}$, `652.08x` at $10^{18}$), complete multiplicativity on $10{,}000$ pairs, and `90` brute-force binary/ternary Siegel character-sum cases (`max_ratio = 1.000000`); runs `16` independent 50-digit `Decimal` manuscript audits; runs static LaTeX/BibTeX/live-Crossref (`70/70` DOIs)/zero-PII audits across all 9 files; and executes live Lean 4.36.0 kernel verification. | Bounded finite computations do **not** prove universal analytic statements for arbitrary $X, N \to \infty$. |
| **`paper/main.tex`** | Contains all complete, unconditional human-readable analytic proofs of Theorems 1.1–1.4 and Proposition 5.1 built exclusively on the 70 strictly peer-reviewed references in `paper/refs.bib`. | External analytic theorems are cited from peer-reviewed journals/books; unrefereed preprints are excluded from `paper/refs.bib`. |

## Repository Layout

- `README.md` — Package overview, main theorems, strict scope separation, and reproduction commands
- `CITATION.cff` — Standard CFF 1.2.0 citation metadata
- `LICENSE` — MIT License
- `.gitignore` — Clean build/cache ignore rules
- `paper/main.tex` — Complete self-contained ArXiv LaTeX manuscript
- `paper/refs.bib` — 70 strictly peer-reviewed BibTeX entries (100% live Crossref `200 OK` DOIs, zero preprints)
- `lean/PrescribedBlockSmoothPiatetskiShapiroGoldbach.lean` — Standalone zero-Mathlib Lean 4.36.0 kernel certificate (8/8 theorems, `< 15s`, literally `[]` zero axioms)
- `python/verify_prescribed_block_smooth_piatetski_shapiro_goldbach.py` — 100% pure-stdlib Python verifier
- `python/README.md` — Verification suite guide

## Quick Reproduction

```bash
lean lean/PrescribedBlockSmoothPiatetskiShapiroGoldbach.lean
python -I python/verify_prescribed_block_smooth_piatetski_shapiro_goldbach.py
```
