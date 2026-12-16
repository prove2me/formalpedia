-- Prove2me | Definitions.hex_42.hex_c8.Def_Chemotaxis_Paper1_WaveStabilityUpgrade
-- name    : Chemotaxis_Paper1_WaveStabilityUpgrade
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T20:49:58.446766+00:00
-- url     : https://prove2.me/theorems/42c8caad-1b71-5a6f-8f48-1ddb414342b4
-- title:
--   Spatial Modulus, Left Tail, and Energy of a Wave Perturbation
-- statement:
--   For $c,\eta\in\mathbb R$, $u\colon\mathbb R^2\to\mathbb R$, and $U\colon\mathbb R\to\mathbb R$, define the perturbation relative to the travelling profile by
--   $$
--   e(t,x)=u(t,x)-U(x-ct).
--   $$
--   An eventual uniform spatial modulus means that for every $\varepsilon>0$ there exist $\delta>0$ and $T\in\mathbb R$ such that for all $t,x,y\in\mathbb R$, if $t\ge T$ and $|x-y|<\delta$, then $|e(t,x)-e(t,y)|<\varepsilon$. Uniform convergence in the left tail means that for every $\varepsilon>0$ there exist $R,T\in\mathbb R$ such that for all $t,x\in\mathbb R$, if $t\ge T$ and $x-ct\le-R$, then $|e(t,x)|<\varepsilon$. Eventual weighted energy integrability means that there exists $T\in\mathbb R$ such that for every $t\ge T$,
--   $$
--   e^{2\eta x}|e(t,x)|^2\in L^1(\mathbb R,dx).
--   $$
--
--   The three conditions specify distinct inputs for a stability upgrade. They provide late-time spatial equicontinuity, uniform smallness far to the left in the moving coordinate, and finiteness of the weighted energy at sufficiently late times.
-- source:
--   Chemotaxis/Paper1/WaveStabilityUpgrade.lean, lines 20-48, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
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
import Mathlib.MeasureTheory.Function.L2Space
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
open Filter Topology MeasureTheory
noncomputable section
namespace Chemotaxis.Paper1
/-- The perturbation in the moving frame. -/
def movingFrameError (c : ℝ) (u : ℝ → ℝ → ℝ) (U : ℝ → ℝ)
    (t x : ℝ) : ℝ :=
  u t x - U (x - c * t)
/-- Eventually, the moving-frame perturbation has a spatial modulus that is
uniform in time.  This is the precise Morrey/equicontinuity input in Step 4. -/
def EventuallyUniformMovingFrameSpatialModulus
    (c : ℝ) (u : ℝ → ℝ → ℝ) (U : ℝ → ℝ) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∃ T : ℝ, ∀ t x y : ℝ,
    T ≤ t → |x - y| < δ →
      |movingFrameError c u U t x - movingFrameError c u U t y| < ε
/-- Uniform convergence of the perturbation at the far-left end of the
moving frame.  It supplies the localization that the right-growing
exponential weight cannot provide. -/
def UniformMovingFrameLeftTailConvergence
    (c : ℝ) (u : ℝ → ℝ → ℝ) (U : ℝ → ℝ) : Prop :=
  ∀ ε > 0, ∃ R T : ℝ, ∀ t x : ℝ,
    T ≤ t → x - c * t ≤ -R → |movingFrameError c u U t x| < ε
/-- Eventual integrability of the weighted perturbation energy.  This is
stated separately because the Bochner integral in Lean is zero for a
non-integrable integrand; a stability proof must rule out that vacuity. -/
def EventuallyIntegrableMovingFrameEnergy
    (η c : ℝ) (u : ℝ → ℝ → ℝ) (U : ℝ → ℝ) : Prop :=
  ∀ᶠ t in atTop,
    Integrable (fun x : ℝ =>
      Real.exp (2 * η * x) * |movingFrameError c u U t x| ^ 2)
end Chemotaxis.Paper1
end
end


