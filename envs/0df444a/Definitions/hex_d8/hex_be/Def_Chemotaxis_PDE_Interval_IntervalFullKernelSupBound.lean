-- Prove2me | Definitions.hex_d8.hex_be.Def_Chemotaxis_PDE_Interval_IntervalFullKernelSupBound
-- name    : Chemotaxis_PDE_Interval_IntervalFullKernelSupBound
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T22:14:14.874172+00:00
-- url     : https://prove2.me/theorems/d8bea8b9-49fa-5e8c-a7f9-5570e29dc4c5
-- title:
--   Unit mass and supremum bound for Neumann heat propagation
-- statement:
--   For every $t>0$ and all real $x,y$, the Neumann heat kernel $K(t,x,y)$ is nonnegative. For every real $x$, it is integrable in $y$ against Lebesgue measure restricted to $[0,1]$ and has unit mass. If $f\colon\mathbb R\to\mathbb R$ and $M\ge0$ satisfy $|f(y)|\le M$ for every real $y$, then for every real $x$,
--   $$
--   \int_0^1K(t,x,y)\,dy=1,\qquad |[S(t)f](x)|\le M.
--   $$
--
--   Nonnegativity and unit mass give a pointwise supremum bound without amplification of the data bound.
-- source:
--   Chemotaxis/PDE/Interval/IntervalFullKernelSupBound.lean, lines 28-84, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_f2.hex_3f.Def_Chemotaxis_PDE_Interval_IntervalFullKernelGradientLinfty
import Definitions.hex_dc.hex_f7.Def_Chemotaxis_PDE_Interval_IntervalFullKernelMass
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
open scoped Topology
namespace Chemotaxis.IntervalNeumannFullKernel
open Chemotaxis.IntervalDomain
/-- The full Neumann kernel is nonnegative. -/
theorem intervalNeumannFullKernel_nonneg {t : ℝ} (ht : 0 < t) (x y : ℝ) :
    0 ≤ intervalNeumannFullKernel t x y := by
  rw [intervalNeumannFullKernel]
  exact tsum_nonneg fun k => add_nonneg (heatKernel_nonneg ht _) (heatKernel_nonneg ht _)
/-- The full Neumann kernel is integrable against `intervalMeasure 1`. -/
theorem intervalNeumannFullKernel_integrable {t : ℝ} (ht : 0 < t) (x : ℝ) :
    Integrable (fun y : ℝ => intervalNeumannFullKernel t x y) (intervalMeasure 1) := by
  simp only [intervalMeasure, intervalSet]
  exact (continuousOn_intervalNeumannFullKernel_snd ht x).integrableOn_Icc
/-- Mass `= 1` against the interval measure (`intervalMeasure 1 = volume.restrict (Icc 0 1)`). -/
theorem intervalNeumannFullKernel_intervalMeasure_integral_eq_one {t : ℝ} (ht : 0 < t) (x : ℝ) :
    (∫ y, intervalNeumannFullKernel t x y ∂(intervalMeasure 1)) = 1 := by
  have hconv :
      (∫ y, intervalNeumannFullKernel t x y ∂(intervalMeasure 1))
        = ∫ y in (0 : ℝ)..1, intervalNeumannFullKernel t x y := by
    rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    simp only [intervalMeasure, intervalSet]
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc]
  rw [hconv]
  exact intervalNeumannFullKernel_integral_eq_one ht x
/-- **Full-kernel `L∞→L∞` (sup) bound.**  `|intervalFullSemigroupOperator t f x| ≤ M`
whenever `|f| ≤ M`. -/
theorem intervalFullSemigroupOperator_Linfty_bound {t : ℝ} (ht : 0 < t)
    {f : ℝ → ℝ} {M : ℝ} (hM : 0 ≤ M) (hf : ∀ y, |f y| ≤ M) (x : ℝ) :
    |intervalFullSemigroupOperator t f x| ≤ M := by
  have _ := hM
  have hkernel_int := intervalNeumannFullKernel_integrable ht x
  have hupper_int : Integrable (fun y => M * intervalNeumannFullKernel t x y) (intervalMeasure 1) :=
    hkernel_int.const_mul M
  have hmass := intervalNeumannFullKernel_intervalMeasure_integral_eq_one ht x
  have hnorm : ‖∫ y, intervalNeumannFullKernel t x y * f y ∂(intervalMeasure 1)‖ ≤ M :=
    calc ‖∫ y, intervalNeumannFullKernel t x y * f y ∂(intervalMeasure 1)‖
        ≤ ∫ y, ‖intervalNeumannFullKernel t x y * f y‖ ∂(intervalMeasure 1) :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ y, M * intervalNeumannFullKernel t x y ∂(intervalMeasure 1) := by
          refine MeasureTheory.integral_mono_of_nonneg
            (Filter.Eventually.of_forall fun y => norm_nonneg _) hupper_int
            (Filter.Eventually.of_forall fun y => ?_)
          change ‖intervalNeumannFullKernel t x y * f y‖
            ≤ M * intervalNeumannFullKernel t x y
          rw [norm_mul, Real.norm_eq_abs,
            abs_of_nonneg (intervalNeumannFullKernel_nonneg ht x y)]
          calc intervalNeumannFullKernel t x y * ‖f y‖
              ≤ intervalNeumannFullKernel t x y * M :=
                mul_le_mul_of_nonneg_left (by simpa [Real.norm_eq_abs] using hf y)
                  (intervalNeumannFullKernel_nonneg ht x y)
            _ = M * intervalNeumannFullKernel t x y := by ring
      _ = M * ∫ y, intervalNeumannFullKernel t x y ∂(intervalMeasure 1) :=
          MeasureTheory.integral_const_mul _ _
      _ = M * 1 := by rw [hmass]
      _ = M := by ring
  rw [Real.norm_eq_abs] at hnorm
  exact hnorm
end Chemotaxis.IntervalNeumannFullKernel
end


