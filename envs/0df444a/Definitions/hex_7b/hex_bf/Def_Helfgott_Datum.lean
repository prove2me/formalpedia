-- Prove2me | Definitions.hex_7b.hex_bf.Def_Helfgott_Datum
-- name    : Helfgott_Datum
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-09T08:26:55.713961+00:00
-- url     : https://prove2.me/theorems/7bbf9958-eb4b-5913-ab9e-3ed2c21f40c7
-- title:
--   Analytic data for the explicit formula: LDatum and PolyDatum
-- statement:
--   Two bundles of analytic hypotheses used by the explicit formula for an entire function $f$. $\mathrm{PolyDatum}(f,B,\kappa)$ records that $f$ is entire, $|f(2+iT)|\ge 0.355$, $|f|\le B$ on the ball of radius $10$ around $2+iT$, $B\ge1$ and monotone in $|T|$, and $\log(B(T_0+m)/0.355)\le \log(B(T_0)/0.355)+\kappa m/T_0$. $\mathrm{LDatum}(f,B,D,C_R)$ additionally assumes $|f(2+iT)|<B(T)$, $\log(B(T)/0.355)\le D+37+2.6|T|$, freedom of zeros in $-1<\Re s<0$ and $\Re s>1$, and $|f'/f|\le C_R$ on $\Re s=3/2$. They are the inputs under which the rectangle identity and the limit of the tail integral give the explicit formula for $\sum_{\rho} x^{\rho}/\rho$; instances are $L(s,\chi)$ for primitive $\chi\ne 1$ and $(s-1)\zeta(s)$.
-- source:
--   [H] Ch. 9 (explicit formula), TernaryGoldbach.Explicit.Datum / ZeroSumGen

import Mathlib
import Mathlib.Analysis.Complex.CauchyIntegral

open Complex Metric

namespace Helfgott

/-- The analytic inputs of the explicit formula for an entire function `f` with a growth datum `B`
and a zero-free vertical line, in the form used for `L(s, χ)` and `(s − 1)ζ(s)`. -/
structure LDatum (f : ℂ → ℂ) (B : ℝ → ℝ) (D CR : ℝ) : Prop where
  diff : Differentiable ℂ f
  center_ge : ∀ T : ℝ, 0.355 ≤ ‖f (2 + T * I)‖
  center_lt : ∀ T : ℝ, ‖f (2 + T * I)‖ < B T
  bound : ∀ T : ℝ, ∀ w ∈ closedBall (2 + T * I) 10, ‖f w‖ ≤ B T
  B_ge : ∀ T : ℝ, 1 ≤ B T
  B_mono : ∀ T T' : ℝ, |T| ≤ |T'| → B T ≤ B T'
  logB_lin : ∀ T : ℝ, Real.log (B T / 0.355) ≤ D + 37 + 2.6 * |T|
  D_nonneg : 0 ≤ D
  nz_strip : ∀ s : ℂ, -1 < s.re → s.re < 0 → f s ≠ 0
  nz_right : ∀ s : ℂ, 1 < s.re → f s ≠ 0
  right_bound : ∀ y : ℝ, ‖logDeriv f (((3 / 2 : ℝ) : ℂ) + y * I)‖ ≤ CR

/-- A polynomial growth datum: `|f| ≤ B` near the line `re = 2`, with `B` monotone in `|T|` and
`log (B T₀/0.355)` growing at most linearly with slope `κ`. -/
structure PolyDatum (f : ℂ → ℂ) (B : ℝ → ℝ) (κ : ℝ) : Prop where
  diff : Differentiable ℂ f
  center_ge : ∀ T : ℝ, 0.355 ≤ ‖f (2 + T * I)‖
  bound : ∀ T : ℝ, ∀ w ∈ closedBall (2 + T * I) 10, ‖f w‖ ≤ B T
  B_ge : ∀ T : ℝ, 1 ≤ B T
  B_mono : ∀ T T' : ℝ, |T| ≤ |T'| → B T ≤ B T'
  growth : ∀ T0 m : ℝ, 0 < T0 → 0 ≤ m →
    Real.log (B (T0 + m) / 0.355) ≤ Real.log (B T0 / 0.355) + κ * m / T0
  κ_nonneg : 0 ≤ κ

end Helfgott


