-- Prove2me | Definitions.hex_dc.hex_5d.Def_Chemotaxis_PDE_Interval_IntervalFullKernelRegularity
-- name    : Chemotaxis_PDE_Interval_IntervalFullKernelRegularity
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T21:41:35.141708+00:00
-- url     : https://prove2.me/theorems/dc5d33dd-4c1d-5048-a392-ccef935396eb
-- title:
--   Cosine heat gradient and homogeneous Neumann conditions
-- statement:
--   For every real $t$ and every $n\in\mathbb N$, the gradient weight of the $n$th cosine mode vanishes at both $x=0$ and $x=1$. The summed gradient value $V(t,a,x)$ also vanishes at both endpoints for every real $t$ and every coefficient sequence $a\colon\mathbb N\to\mathbb R$. If $t>0$ and $|a_n|\le M$ for every $n\in\mathbb N$ for some real $M$, the cosine heat value $U$ satisfies
--   $$
--   \partial_x U(t,a,x)=V(t,a,x)\qquad\text{for every }x\in\mathbb R.
--   $$
--
--   The derivative identity connects the endpoint cancellation of the gradient series to the homogeneous Neumann conditions $\partial_xU(t,a,0)=\partial_xU(t,a,1)=0$ under the positive-time and bounded-coefficient hypotheses.
-- source:
--   Chemotaxis/PDE/Interval/IntervalFullKernelRegularity.lean, lines 59-148, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_fe.hex_52.Def_Chemotaxis_PDE_Interval_HeatKernelGradientEstimates
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.MulExpNegMulSq
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic
import Mathlib.Topology.Order.LiminfLimsup

set_option maxSynthPendingDepth 3

section
open Chemotaxis.PDE
open MeasureTheory
open scoped Real
noncomputable section
namespace Chemotaxis.IntervalFullKernelRegularity
open Chemotaxis.IntervalDomain
open Chemotaxis.HeatKernelGradientEstimates
/-- Each spatial-gradient term-weight vanishes at `x = 0` (it carries
`sin(nπ·0) = 0`). -/
theorem unitIntervalCosineHeatGradientPointWeight_zero_at_zero (t : ℝ) (n : ℕ) :
    unitIntervalCosineHeatGradientPointWeight t 0 n = 0 := by
  unfold unitIntervalCosineHeatGradientPointWeight
  simp
/-- Each spatial-gradient term-weight vanishes at `x = 1` (it carries
`sin(nπ·1) = sin(nπ) = 0`). -/
theorem unitIntervalCosineHeatGradientPointWeight_zero_at_one (t : ℝ) (n : ℕ) :
    unitIntervalCosineHeatGradientPointWeight t 1 n = 0 := by
  unfold unitIntervalCosineHeatGradientPointWeight
  have hsin : Real.sin ((n : ℝ) * Real.pi * 1) = 0 := by
    rw [mul_one]
    simp [Real.sin_nat_mul_pi n]
  rw [hsin]
  ring
/-- The spatial-gradient *series* of the cosine heat value vanishes at `x = 0`. -/
theorem unitIntervalCosineHeatGradientValue_eq_zero_at_zero (t : ℝ) (a : ℕ → ℝ) :
    unitIntervalCosineHeatGradientValue t a 0 = 0 := by
  unfold unitIntervalCosineHeatGradientValue
  have : (fun n => unitIntervalCosineHeatGradientPointWeight t 0 n * a n)
      = fun _ : ℕ => (0 : ℝ) := by
    funext n
    rw [unitIntervalCosineHeatGradientPointWeight_zero_at_zero t n, zero_mul]
  rw [this, tsum_zero]
/-- The spatial-gradient *series* of the cosine heat value vanishes at `x = 1`. -/
theorem unitIntervalCosineHeatGradientValue_eq_zero_at_one (t : ℝ) (a : ℕ → ℝ) :
    unitIntervalCosineHeatGradientValue t a 1 = 0 := by
  unfold unitIntervalCosineHeatGradientValue
  have : (fun n => unitIntervalCosineHeatGradientPointWeight t 1 n * a n)
      = fun _ : ℕ => (0 : ℝ) := by
    funext n
    rw [unitIntervalCosineHeatGradientPointWeight_zero_at_one t n, zero_mul]
  rw [this, tsum_zero]
/-- The first spatial derivative of the cosine heat value equals the gradient
value everywhere (bounded coefficients, `t > 0`). -/
theorem unitIntervalCosineHeatValue_deriv_eq_gradientValue
    {t : ℝ} (ht : 0 < t) {a : ℕ → ℝ} {M : ℝ}
    (hM : ∀ n, |a n| ≤ M) (x : ℝ) :
    deriv (fun z : ℝ => unitIntervalCosineHeatValue t a z) x =
      unitIntervalCosineHeatGradientValue t a x := by
  -- gradient majorant (reciprocal-cube), reused from the bootstrap derivation
  set Cg : ℝ := 4 / (t ^ 2 * Real.pi ^ 3) with hCg
  have hCg0 : (0 : ℝ) ≤ Cg := by rw [hCg]; positivity
  have hgrad_majorant : Summable (fun n =>
      Cg * unitIntervalCosineReciprocalCubeTerm n * |M|) := by
    have := (unitIntervalCosineReciprocalCubeTerm_summable.mul_left
      Cg).mul_right |M|
    simpa [mul_assoc] using this
  have hgrad_bound : ∀ n y,
      ‖unitIntervalCosineHeatGradientPointWeight t y n * a n‖ ≤
        Cg * unitIntervalCosineReciprocalCubeTerm n * |M| := by
    intro n y
    have hMn : |a n| ≤ |M| := le_trans (hM n) (le_abs_self M)
    rw [Real.norm_eq_abs, abs_mul]
    have hw := unitIntervalCosineHeatGradientPointWeight_abs_le_reciprocal_cube ht y n
    calc |unitIntervalCosineHeatGradientPointWeight t y n| * |a n|
        ≤ (Cg * unitIntervalCosineReciprocalCubeTerm n) * |M| := by
          refine mul_le_mul hw hMn (abs_nonneg _) ?_
          exact mul_nonneg hCg0 (unitIntervalCosineReciprocalCubeTerm_nonneg n)
      _ = _ := by ring
  -- value summability at `x`
  have hval_summable : Summable
      (fun n => unitIntervalCosineHeatPointWeight t x n * a n) := by
    have hbound : ∀ n,
        ‖unitIntervalCosineHeatPointWeight t x n * a n‖ ≤
          Real.exp (-t * unitIntervalCosineEigenvalue n) * |M| := by
      intro n
      have hMn : |a n| ≤ |M| := le_trans (hM n) (le_abs_self M)
      rw [Real.norm_eq_abs, abs_mul]
      have hw : |unitIntervalCosineHeatPointWeight t x n| ≤
          Real.exp (-t * unitIntervalCosineEigenvalue n) := by
        unfold unitIntervalCosineHeatPointWeight
        rw [abs_mul, abs_of_nonneg (Real.exp_nonneg _)]
        have hmode : |unitIntervalCosineMode n x| ≤ 1 := by
          unfold unitIntervalCosineMode; exact Real.abs_cos_le_one _
        calc Real.exp (-t * unitIntervalCosineEigenvalue n) *
              |unitIntervalCosineMode n x|
            ≤ Real.exp (-t * unitIntervalCosineEigenvalue n) * 1 :=
              mul_le_mul_of_nonneg_left hmode (Real.exp_nonneg _)
          _ = Real.exp (-t * unitIntervalCosineEigenvalue n) := by ring
      exact mul_le_mul hw hMn (abs_nonneg _) (Real.exp_nonneg _)
    refine Summable.of_norm_bounded ?_ hbound
    exact (unitIntervalCosineHeatTrace_single_exp_summable ht).mul_right |M|
  exact unitIntervalCosineHeatValue_deriv_of_summable_bound
    (t := t) (x := x) (x₀ := x) hgrad_majorant hgrad_bound hval_summable
end Chemotaxis.IntervalFullKernelRegularity
end
end


