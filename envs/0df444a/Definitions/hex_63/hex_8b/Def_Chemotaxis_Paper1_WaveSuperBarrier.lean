-- Prove2me | Definitions.hex_63.hex_8b.Def_Chemotaxis_Paper1_WaveSuperBarrier
-- name    : Chemotaxis_Paper1_WaveSuperBarrier
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T21:44:09.928841+00:00
-- url     : https://prove2.me/theorems/638b6793-f99e-5914-9c94-a45a9874f7b4
-- title:
--   Upper Barrier Value and Derivative Behaviour at the Interface
-- statement:
--   Let $B(y)=\min\{M,e^{-\kappa y}\}$ on $\mathbb R$, and suppose $e^{-\kappa x}=M$. Then $B(x)=M$. Write $D$ for the ordinary derivative where it exists and zero otherwise. If $\kappa>0$, the derivative agrees with the following expressions on sufficiently small punctured one-sided neighbourhoods of $x$
--   $$
--   DB(y)=0\quad\text{on the left},\qquad DB(y)=-\kappa e^{-\kappa y}\quad\text{on the right}.
--   $$
--   If $\kappa>0$ and $M>0$, the respective one-sided limits are $0$ and $-\kappa M$. The barrier is not differentiable at $x$, and $DB$ is discontinuous and not differentiable there. With the stated convention, $DB(x)=0$ and $D(DB)(x)=0$.
--
--   These auxiliary facts characterize the corner of the upper barrier and distinguish the assigned derivative values at the interface from classical differentiability there.
-- source:
--   Chemotaxis/Paper1/WaveSuperBarrier.lean, lines 14-116, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_c1.hex_a4.Def_Chemotaxis_Paper1_TravelingWaveEstimatesBase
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
open Chemotaxis.Paper1
open Filter Topology
namespace Chemotaxis.Paper1
variable {p : CMParams} {c κ M : ℝ} {u : ℝ → ℝ}
/-- At the free interface `exp (-κ x) = M`, the upper barrier value is `M`. -/
theorem upperBarrier_eq_M_at_interface {κ M x : ℝ}
    (hx : Real.exp (-κ * x) = M) :
    upperBarrier κ M x = M :=
  upperBarrier_eq_M_of_le_exp hx.ge
/-- At the free interface the (classical) first derivative of the barrier is the
junk value `0`, since the barrier is not differentiable there. -/
theorem upperBarrier_deriv_eq_zero_at_interface {κ M x : ℝ}
    (hκ : 0 < κ) (hM : 0 < M) (hx : Real.exp (-κ * x) = M) :
    deriv (upperBarrier κ M) x = 0 :=
  deriv_zero_of_not_differentiableAt
    (not_differentiableAt_upperBarrier_of_interface hκ hM hx)
/-- On a punctured LEFT neighbourhood of the interface the barrier's derivative
is constantly `0` (we are inside the constant region). -/
theorem upperBarrier_deriv_eventuallyEq_zero_left {κ M x : ℝ}
    (hκ : 0 < κ) (hx : Real.exp (-κ * x) = M) :
    deriv (upperBarrier κ M) =ᶠ[𝓝[Set.Iio x] x] fun _ : ℝ => 0 := by
  filter_upwards [self_mem_nhdsWithin] with y hy
  have hyexp : M < Real.exp (-κ * y) := by
    rw [← hx]
    apply Real.exp_lt_exp.mpr
    have hylt : y < x := hy
    nlinarith [hylt, hκ]
  exact upperBarrier_deriv_eq_zero_of_const_lt hyexp
/-- On a punctured RIGHT neighbourhood of the interface the barrier's derivative
equals `-κ · e^{-κ y}` (we are inside the exponential region). -/
theorem upperBarrier_deriv_eventuallyEq_exp_right {κ M x : ℝ}
    (hκ : 0 < κ) (hx : Real.exp (-κ * x) = M) :
    deriv (upperBarrier κ M) =ᶠ[𝓝[Set.Ioi x] x]
      fun y : ℝ => -κ * expDecay κ y := by
  filter_upwards [self_mem_nhdsWithin] with y hy
  have hyexp : Real.exp (-κ * y) < M := by
    rw [← hx]
    apply Real.exp_lt_exp.mpr
    have hylt : x < y := hy
    nlinarith [hylt, hκ]
  exact upperBarrier_deriv_eq_exp_of_lt hyexp
/-- The barrier's derivative is DISCONTINUOUS at the interface: the left limit is
`0`, the right limit is `-κ M ≠ 0`.  Therefore `deriv (upperBarrier κ M)` is not
differentiable at the interface. -/
theorem not_differentiableAt_deriv_upperBarrier_of_interface {κ M x : ℝ}
    (hκ : 0 < κ) (hM : 0 < M) (hx : Real.exp (-κ * x) = M) :
    ¬ DifferentiableAt ℝ (deriv (upperBarrier κ M)) x := by
  intro hdiff
  have hcont : ContinuousAt (deriv (upperBarrier κ M)) x := hdiff.continuousAt
  -- left limit = 0
  have hleft : Tendsto (deriv (upperBarrier κ M))
      (𝓝[Set.Iio x] x) (𝓝 (deriv (upperBarrier κ M) x)) :=
    hcont.continuousWithinAt.tendsto
  have hleft0 : Tendsto (deriv (upperBarrier κ M))
      (𝓝[Set.Iio x] x) (𝓝 0) :=
    Tendsto.congr'
      (upperBarrier_deriv_eventuallyEq_zero_left hκ hx).symm
      (tendsto_const_nhds)
  -- the left filter is nontrivial
  have hbot : (𝓝[Set.Iio x] x).NeBot := by
    rw [← mem_closure_iff_nhdsWithin_neBot, closure_Iio]
    exact Set.mem_Iic.mpr le_rfl
  have hval0 : deriv (upperBarrier κ M) x = 0 :=
    tendsto_nhds_unique hleft hleft0
  -- right limit = -κ M
  have hright : Tendsto (deriv (upperBarrier κ M))
      (𝓝[Set.Ioi x] x) (𝓝 (deriv (upperBarrier κ M) x)) :=
    hcont.continuousWithinAt.tendsto
  have hexp_tendsto :
      Tendsto (fun y : ℝ => -κ * expDecay κ y)
        (𝓝[Set.Ioi x] x) (𝓝 (-κ * expDecay κ x)) := by
    have hc : Continuous (fun y : ℝ => -κ * expDecay κ y) :=
      continuous_const.mul (expDecay_continuous κ)
    exact (hc.continuousWithinAt).tendsto
  have hrightexp : Tendsto (deriv (upperBarrier κ M))
      (𝓝[Set.Ioi x] x) (𝓝 (-κ * expDecay κ x)) :=
    Tendsto.congr'
      (upperBarrier_deriv_eventuallyEq_exp_right hκ hx).symm
      hexp_tendsto
  have hbotR : (𝓝[Set.Ioi x] x).NeBot := by
    rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioi]
    exact Set.mem_Ici.mpr le_rfl
  have hvalR : deriv (upperBarrier κ M) x = -κ * expDecay κ x :=
    tendsto_nhds_unique hright hrightexp
  -- combine: 0 = -κ M
  have hExpM : expDecay κ x = M := by simpa [expDecay] using hx
  have hzero : -κ * M = 0 := by
    rw [hval0] at hvalR
    rw [hExpM] at hvalR
    linarith [hvalR]
  have hnonzero : -κ * M ≠ 0 :=
    mul_ne_zero (neg_ne_zero.mpr (ne_of_gt hκ)) (ne_of_gt hM)
  exact hnonzero hzero
/-- At the interface, the (classical) second derivative of the barrier is the
junk value `0`. -/
theorem upperBarrier_iteratedDeriv_two_eq_zero_at_interface {κ M x : ℝ}
    (hκ : 0 < κ) (hM : 0 < M) (hx : Real.exp (-κ * x) = M) :
    iteratedDeriv 2 (upperBarrier κ M) x = 0 := by
  rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_zero]
  change deriv (deriv (upperBarrier κ M)) x = 0
  exact deriv_zero_of_not_differentiableAt
    (not_differentiableAt_deriv_upperBarrier_of_interface hκ hM hx)
end Chemotaxis.Paper1
end


