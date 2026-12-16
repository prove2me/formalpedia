-- Prove2me | Definitions.hex_8a.hex_64.Def_Chemotaxis_Paper1_WaveRotheMaxPrincipleClosers
-- name    : Chemotaxis_Paper1_WaveRotheMaxPrincipleClosers
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T20:49:55.768634+00:00
-- url     : https://prove2.me/theorems/8a64f64a-b89b-5e63-90ad-35631cb1caa5
-- title:
--   Second Derivative Inequalities at Local Maxima
-- statement:
--   Write $D$ for the ordinary derivative where it exists and zero otherwise. If $f\colon\mathbb R\to\mathbb R$ is continuous at a local maximum $x_0$, then $D(Df)(x_0)\le0$. Equivalently, the second iterated derivative is nonpositive there. If $W,B\colon\mathbb R\to\mathbb R$ are both $C^2$ at $x_0$ and $W-B$ has a local maximum there, then
--   $$
--   W''(x_0)\le B''(x_0).
--   $$
--
--   These auxiliary facts supply the curvature inequality for comparing a profile and a barrier at a local maximum of their difference.
-- source:
--   Chemotaxis/Paper1/WaveRotheMaxPrincipleClosers.lean, lines 46-98, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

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
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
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
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Topology.Order.LiminfLimsup

set_option maxSynthPendingDepth 3

section
open Filter Topology Set Real
noncomputable section
namespace Chemotaxis.Paper1
variable {c lam : ℝ}
/-- **2nd-derivative test at a local max.**  If `f : ℝ → ℝ` is continuous at `x₀`
and has a local maximum there, then `deriv (deriv f) x₀ ≤ 0`. -/
theorem deriv_deriv_nonpos_of_isLocalMax
    {f : ℝ → ℝ} {x₀ : ℝ} (hmax : IsLocalMax f x₀) (hc : ContinuousAt f x₀) :
    deriv (deriv f) x₀ ≤ 0 := by
  by_contra hpos
  push Not at hpos  -- hpos : 0 < deriv (deriv f) x₀
  have hd0 : deriv f x₀ = 0 := hmax.deriv_eq_zero
  -- forward 2nd-derivative test ⟹ f also has a local MIN at x₀
  have hmin : IsLocalMin f x₀ := isLocalMin_of_deriv_deriv_pos hpos hd0 hc
  -- both local min and local max ⟹ f is eventually constant near x₀
  have hconst : f =ᶠ[𝓝 x₀] (fun _ => f x₀) :=
    eventuallyEq_of_isMinFilter_of_isMaxFilter hmin hmax
  -- hence deriv f =ᶠ deriv (const) = 0 near x₀
  have hderiv_const : deriv f =ᶠ[𝓝 x₀] deriv (fun _ : ℝ => f x₀) :=
    hconst.deriv
  have hderiv_zero : deriv f =ᶠ[𝓝 x₀] (fun _ : ℝ => (0 : ℝ)) := by
    refine hderiv_const.trans ?_
    filter_upwards with x using deriv_const x _
  -- so (deriv f)' x₀ = (fun _ => 0)' x₀ = 0
  have : deriv (deriv f) x₀ = deriv (fun _ : ℝ => (0 : ℝ)) x₀ :=
    hderiv_zero.deriv_eq
  rw [this, deriv_const] at hpos
  exact lt_irrefl 0 hpos
end Chemotaxis.Paper1
end
end

section
open Chemotaxis.Paper1
open Filter Topology Set Real
noncomputable section
namespace Chemotaxis.Paper1
variable {c lam : ℝ}
/-- The same in `iteratedDeriv 2` form. -/
theorem iteratedDeriv2_nonpos_of_isLocalMax
    {f : ℝ → ℝ} {x₀ : ℝ} (hmax : IsLocalMax f x₀) (hc : ContinuousAt f x₀) :
    iteratedDeriv 2 f x₀ ≤ 0 := by
  have h := deriv_deriv_nonpos_of_isLocalMax hmax hc
  simpa [iteratedDeriv_succ, iteratedDeriv_zero] using h
/-- **Discharge of hypothesis (a).**  For `W, B : ℝ → ℝ` that are `ContDiffAt ℝ 2`
at `x₀`, if `W − B` has a local max at `x₀`, then `iteratedDeriv 2 W x₀ ≤
iteratedDeriv 2 B x₀`. -/
theorem iteratedDeriv2_le_of_isLocalMax_sub
    {W B : ℝ → ℝ} {x₀ : ℝ}
    (hWC2 : ContDiffAt ℝ 2 W x₀) (hBC2 : ContDiffAt ℝ 2 B x₀)
    (hmax : IsLocalMax (fun x => W x - B x) x₀) :
    iteratedDeriv 2 W x₀ ≤ iteratedDeriv 2 B x₀ := by
  -- `W − B` is continuous at x₀ (differentiable, since ContDiffAt 2 ≥ ContDiffAt 1)
  have hWcont : ContinuousAt W x₀ :=
    (hWC2.continuousAt)
  have hBcont : ContinuousAt B x₀ :=
    (hBC2.continuousAt)
  have hc : ContinuousAt (fun x => W x - B x) x₀ := hWcont.sub hBcont
  have h := iteratedDeriv2_nonpos_of_isLocalMax hmax hc
  -- linearity:  iteratedDeriv 2 (W − B) = iteratedDeriv 2 W − iteratedDeriv 2 B
  have hlin : iteratedDeriv 2 (fun x => W x - B x) x₀
      = iteratedDeriv 2 W x₀ - iteratedDeriv 2 B x₀ :=
    iteratedDeriv_fun_sub hWC2 hBC2
  rw [hlin] at h
  linarith
end Chemotaxis.Paper1
end
end


