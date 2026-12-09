-- Prove2me | Definitions.hex_5a.hex_59.Def_Helfgott_ZeroRect
-- name    : Helfgott_ZeroRect
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-09T08:27:32.95089+00:00
-- url     : https://prove2.me/theorems/5a5974fa-5417-590c-b1d3-52033ad16fe0
-- title:
--   Zeros of an entire function in the explicit-formula rectangle
-- statement:
--   For an entire $f$ and real $T$, the rectangle is $[-1/2,3/2]\times[-T,T]$ with corners $z_T=-1/2-iT$, $w_T=3/2+iT$; the disc $|w-2|\le R_T$, $R_T=2(T+3)$, contains it. $\mathrm{div}_B f$ is the divisor of $f$ on that disc, $\mathrm{zerosIn}\,f\,c\,R\,r$ lists its zeros with $|u-c|<r$, and $\mathrm{zerosRectD}\,f\,T$ keeps only those strictly inside the rectangle, with $\mathrm{multRectD}\,f\,T\,u$ the multiplicity. These are the zero sets summed in the explicit formula $\sum_{\rho}m_{\rho}M(\rho)x^{\rho}$, so that the truncated rectangle sum converges to the full zero sum as $T\to\infty$.
-- source:
--   [H] Ch. 9; TernaryGoldbach.Explicit.Landau / ExplicitFormula / Datum

import Mathlib
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Meromorphic.Divisor

open Complex Metric Set

namespace Helfgott

/-- The divisor of `f` on the closed ball of centre `c` and radius `R`. -/
noncomputable abbrev divB (f : ℂ → ℂ) (c : ℂ) (R : ℝ) := MeromorphicOn.divisor f (closedBall c R)

/-- The zeros of `f` inside `‖u − c‖ < r`, among the zeros in `closedBall c R`, counted once each
(with their multiplicities available through `divB`). -/
noncomputable def zerosIn (f : ℂ → ℂ) (c : ℂ) (R r : ℝ) : Finset ℂ :=
  ((MeromorphicOn.divisor f (closedBall c R)).finiteSupport (isCompact_closedBall c R)).toFinset.filter
    (fun u => ‖u - c‖ < r)

/-- Lower-left corner of the rectangle `[-1/2, 3/2] × [-T, T]`. -/
noncomputable def zT (T : ℝ) : ℂ := ((-1 / 2 : ℝ) : ℂ) + (-T : ℝ) * I

/-- Upper-right corner of the rectangle `[-1/2, 3/2] × [-T, T]`. -/
noncomputable def wT (T : ℝ) : ℂ := ((3 / 2 : ℝ) : ℂ) + (T : ℝ) * I

/-- Radius of the disc containing the rectangle `[-1/2, 3/2] × [-T, T]` around `2`. -/
noncomputable def RT (T : ℝ) : ℝ := 2 * (T + 3)

/-- The zeros of `f` strictly inside the rectangle `[-1/2, 3/2] × [-T, T]`. -/
noncomputable def zerosRectD (f : ℂ → ℂ) (T : ℝ) : Finset ℂ :=
  (zerosIn f 2 (RT T) (RT T / 2)).filter
    (fun u => (zT T).re < u.re ∧ u.re < (wT T).re ∧ (zT T).im < u.im ∧ u.im < (wT T).im)

/-- Multiplicity of `u` as a zero of `f` inside the rectangle. -/
noncomputable def multRectD (f : ℂ → ℂ) (T : ℝ) (u : ℂ) : ℕ :=
  (divB f 2 (RT T) u).toNat

end Helfgott


