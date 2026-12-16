-- Prove2me | Definitions.hex_2c.hex_84.Def_Chemotaxis_Paper1_NoSmallLeftPocket
-- name    : Chemotaxis_Paper1_NoSmallLeftPocket
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T20:49:53.471355+00:00
-- url     : https://prove2.me/theorems/2c84025f-9caa-5145-8d3b-3ed9a87ae435
-- title:
--   Coercivity on the small positive density set
-- statement:
--   For real-valued functions $U$, $B$, and $Q$ on $\mathbb R$ and constants $\eta,b_0,q_0>0$, the small-density condition requires the following equation and bounds at every $x$ with $0<U(x)\le\eta$.
--   $$
--   U''(x)+B(x)U'(x)+Q(x)U(x)=0,\qquad B(x)\ge b_0,\qquad Q(x)\ge q_0.
--   $$
--   A separate auxiliary fact states that if $f$ is continuous at $z$, has a local minimum there, and satisfies $f'(z)=0$, then $f''(z)\ge0$.
--
--   The definition isolates the equation and coefficient bounds used at small positive densities. The auxiliary fact supplies the curvature inequality at a possible local minimum.
-- source:
--   Chemotaxis/Paper1/NoSmallLeftPocket.lean, lines 33-76, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convolution
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.MulExpNegMulSq
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.Order.Filter.Basic
import Mathlib.Tactic
import Mathlib.Topology.Order.LiminfLimsup

set_option maxSynthPendingDepth 3

section
namespace Chemotaxis.Paper1
noncomputable section
open Filter Topology Set
/-- On the small-density set `{0 < U ≤ η}`, `U` solves the linearised stationary
equation `U'' + B U' + Q U = 0` with positive drift `B ≥ b0` and positive
zeroth-order coefficient `Q ≥ q0`. -/
structure SmallDensityCoercive
    (U B Q : ℝ → ℝ) (η b0 q0 : ℝ) : Prop where
  hη : 0 < η
  hb0 : 0 < b0
  hq0 : 0 < q0
  eq_on : ∀ x, 0 < U x → U x ≤ η →
    deriv (deriv U) x + B x * deriv U x + Q x * U x = 0
  B_ge : ∀ x, 0 < U x → U x ≤ η → b0 ≤ B x
  Q_ge : ∀ x, 0 < U x → U x ≤ η → q0 ≤ Q x
/-- Necessary second-derivative test: at a local minimum where the first
derivative vanishes, the second derivative is nonnegative. -/
lemma deriv_deriv_nonneg_of_isLocalMin
    {f : ℝ → ℝ} {z : ℝ} (hcont : ContinuousAt f z)
    (hmin : IsLocalMin f z) (hd : deriv f z = 0) :
    0 ≤ deriv (deriv f) z := by
  by_contra hlt
  rw [not_le] at hlt
  have hmax : IsLocalMax f z := isLocalMax_of_deriv_deriv_neg hlt hd hcont
  have hconst : ∀ᶠ x in 𝓝 z, f x = f z := by
    filter_upwards [hmin, hmax] with x hxmin hxmax
    exact le_antisymm hxmax hxmin
  have hderiv0 : ∀ᶠ x in 𝓝 z, deriv f x = 0 := by
    have hfconst : f =ᶠ[𝓝 z] (fun _ => f z) := hconst
    filter_upwards [hfconst.eventuallyEq_nhds] with x hx
    rw [hx.deriv_eq]; simp
  have heq : deriv (deriv f) z = deriv (fun _ => (0 : ℝ)) z :=
    Filter.EventuallyEq.deriv_eq hderiv0
  rw [heq] at hlt; simp at hlt
end
end Chemotaxis.Paper1
end


