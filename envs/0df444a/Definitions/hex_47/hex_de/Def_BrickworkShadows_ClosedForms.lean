-- Prove2me | Definitions.hex_47.hex_de.Def_BrickworkShadows_ClosedForms
-- name    : BrickworkShadows_ClosedForms
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T08:38:06.327907+00:00
-- url     : https://prove2.me/theorems/47de1d56-9a92-5a23-935e-6518e8db0b07
-- title:
--   The closed forms $\Sigma_{pb}(m)$, $\Sigma_{ob}(m)$ (Eqs. (10), (11)) and the Appendix D constants $a,|b/a|,c,d',\Gamma,\Delta$
-- statement:
--   For even $m$, $k=m/2$: $\Sigma_{pb}(m)=\big((\sqrt{41}+5)^k+(-1)^k(\sqrt{41}-5)^k\big)/(5\sqrt2)^m$ and $\Sigma_{ob}(m)=\frac{5}{2\sqrt{41}}\big((25-3\sqrt{41})(\sqrt{41}+5)^k+(-1)^{k+1}(25+3\sqrt{41})(\sqrt{41}-5)^k\big)/(5\sqrt2)^m$. Appendix D: $a=(\sqrt{41}+5)^{1/2}/(5\sqrt2)$; $r=|b/a|=((\sqrt{41}-5)/(\sqrt{41}+5))^{1/2}$ for the complex $b=i(\sqrt{41}-5)^{1/2}/(5\sqrt2)$; $c=5(25-3\sqrt{41})/(2\sqrt{41})$; $d'=5(25+3\sqrt{41})/(2\sqrt{41})$ (the paper's $d$, a constant); $\Gamma=\frac1c\cdot\frac1{1-(d'/c)|b/a|^4}$; $\Delta=1/a$.
--
--   **Formalization Note** $\Sigma_{pb}$, $\Sigma_{ob}$ use $m/2$ (natural division) and are only evaluated at even arguments. $b$ is complex; the theorems use the real $r$ and the sign $(-1)^{n/2}$, since $b^n=(-1)^{n/2}r^na^n$ for even $n$.
-- source:
--   arXiv:2211.09835v2, Theorem 1, Eqs. (10)-(11), p. 6; App. D, p. 24

import Mathlib

/-!
# The closed forms `Σ_pb(m)`, `Σ_ob(m)` and the Appendix D constants

Arienzo, Heinrich, Roth, Kliesch, arXiv:2211.09835v2, Theorem 1, Eqs. (10), (11), p. 6;
Appendix D, p. 24.

For `m` even, writing `k = m/2`:
* `Σ_pb(m) = ((√41 + 5)^k + (−1)^k (√41 − 5)^k) / (5√2)^m` (Eq. (10));
* `Σ_ob(m) = (5/(2√41)) ((25 − 3√41)(√41 + 5)^k + (−1)^{k+1}(25 + 3√41)(√41 − 5)^k) / (5√2)^m`
  (Eq. (11)).
The paper defines them for even `m` only; every use in this mission is at an even argument (`2M`
or `2l + 2`), where `m / 2` is exact.

Appendix D constants:
* `a = (√41 + 5)^{1/2} / (5√2)`;
* `r = |b/a| = (√41 − 5)^{1/2} / (√41 + 5)^{1/2}`, where the paper's
  `b = i(√41 − 5)^{1/2}/(5√2)` is complex: for even `n`, `b^n = (−1)^{n/2} r^n a^n`;
* `c = 5(25 − 3√41)/(2√41)`, `d' = 5(25 + 3√41)/(2√41)` (the paper calls the latter `d`; it is
  not the dimension);
* `Γ = (1/c) / (1 − (d'/c)|b/a|⁴)`, `Δ = 1/a`.
-/

namespace BrickworkShadows

/-- `Σ_pb(m)`, Eq. (10) (for even `m`). -/
noncomputable def sigmaPB (m : ℕ) : ℝ :=
  ((Real.sqrt 41 + 5) ^ (m / 2) + (-1) ^ (m / 2) * (Real.sqrt 41 - 5) ^ (m / 2)) /
    (5 * Real.sqrt 2) ^ m

/-- `Σ_ob(m)`, Eq. (11) (for even `m`). -/
noncomputable def sigmaOB (m : ℕ) : ℝ :=
  5 / (2 * Real.sqrt 41) *
    ((25 - 3 * Real.sqrt 41) * (Real.sqrt 41 + 5) ^ (m / 2) +
      (-1) ^ (m / 2 + 1) * (25 + 3 * Real.sqrt 41) * (Real.sqrt 41 - 5) ^ (m / 2)) /
    (5 * Real.sqrt 2) ^ m

/-- Appendix D: `a = (√41 + 5)^{1/2} / (5√2)`. -/
noncomputable def constA : ℝ := Real.sqrt (Real.sqrt 41 + 5) / (5 * Real.sqrt 2)

/-- Appendix D: `r = |b/a| = (√41 − 5)^{1/2} / (√41 + 5)^{1/2}`. -/
noncomputable def constR : ℝ := Real.sqrt (Real.sqrt 41 - 5) / Real.sqrt (Real.sqrt 41 + 5)

/-- Appendix D: `c = 5(25 − 3√41)/(2√41)`. -/
noncomputable def constC : ℝ := 5 * (25 - 3 * Real.sqrt 41) / (2 * Real.sqrt 41)

/-- Appendix D: `d' = 5(25 + 3√41)/(2√41)` (the paper's `d`, a constant, not the dimension). -/
noncomputable def constD : ℝ := 5 * (25 + 3 * Real.sqrt 41) / (2 * Real.sqrt 41)

/-- Appendix D: `Γ = (1/c) · 1/(1 − (d'/c)|b/a|⁴)`. -/
noncomputable def constGamma : ℝ := (1 / constC) * (1 / (1 - (constD / constC) * constR ^ 4))

/-- Appendix D: `Δ = 1/a`. -/
noncomputable def constDelta : ℝ := 1 / constA

end BrickworkShadows


