-- Prove2me | Definitions.hex_07.hex_54.Def_Chemotaxis_Paper2_IntervalFullKernelSecondDerivInteriorHolder
-- name    : Chemotaxis_Paper2_IntervalFullKernelSecondDerivInteriorHolder
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T22:29:51.60671+00:00
-- url     : https://prove2.me/theorems/0754a66a-6803-547f-8e46-051335680dce
-- title:
--   Neumann second-derivative smoothing from interior Hölder data
-- statement:
--   Let $t>0$ and $0<\theta<1$. Suppose $h$ is almost everywhere strongly measurable for Lebesgue measure restricted to $[0,1]$ and satisfies $|h(y)|\le C$ for every $y\in\mathbb R$. Assume that for some $H_0\ge0$,
--   $$
--   |h(p)-h(q)|\le H_0|p-q|^\theta\qquad\text{for all }p,q\in(0,1).
--   $$
--   The full Neumann heat evolution satisfies a spatial second-derivative sup-norm estimate with time factor $t^{-1+\theta/2}$. The values of $h$ at $0$ and $1$ need not agree with its interior limits and remain subject to the pointwise bound.
--
--   The estimate controls the short-time second derivative using a Hölder modulus imposed only on the open spatial interval.
-- source:
--   Chemotaxis/Paper2/IntervalFullKernelSecondDerivInteriorHolder.lean, lines 18-112, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_bf.hex_e0.Def_Chemotaxis_PDE_Interval_IntervalFullKernelSecondDerivCtheta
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
open MeasureTheory Filter
open scoped Topology
noncomputable section
namespace Chemotaxis.IntervalNeumannFullKernel
open Chemotaxis.IntervalDomain
/-- Interior-Holder version of `neumannHeatSecondDeriv_Ctheta_to_Linfty`.
The bounded measurable source may have arbitrary endpoint values. -/
theorem neumannHeatSecondDeriv_interiorCtheta_to_Linfty
    {t theta : ℝ} (ht : 0 < t)
    (htheta0 : 0 < theta) (htheta1 : theta < 1) {h : ℝ → ℝ}
    (hh_meas : AEStronglyMeasurable h (intervalMeasure 1))
    {Ch : ℝ} (hh : ∀ y, |h y| ≤ Ch) {Hh : ℝ} (hHh_nn : 0 ≤ Hh)
    (hHh : ∀ a ∈ Set.Ioo (0 : ℝ) 1, ∀ b ∈ Set.Ioo (0 : ℝ) 1,
      |h a - h b| ≤ Hh * |a - b| ^ theta)
    {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    |deriv (fun z : ℝ => deriv
      (fun w : ℝ => intervalFullSemigroupOperator t h w) z) x| ≤
      weightedHeatHessConst theta * t ^ (-1 + theta / 2 : ℝ) * Hh := by
  have hxIcc := Set.Ioo_subset_Icc_self hx
  have hrepr :=
    (intervalFullSemigroupOperator_hasDerivAt_deriv_fst ht hh_meas hh x).deriv
  rw [hrepr]
  set K : ℝ → ℝ := fun y =>
    deriv (fun z : ℝ => deriv
      (fun w : ℝ => intervalNeumannFullKernel t w y) z) x with hK
  have hKcont : ContinuousOn K (Set.Icc (0 : ℝ) 1) :=
    continuousOn_secondDeriv_intervalNeumannFullKernel_fst ht x
  have hKint : Integrable K (intervalMeasure 1) := by
    simp only [intervalMeasure, intervalSet]
    exact hKcont.integrableOn_Icc
  have hbdd : ∀ᵐ y ∂(intervalMeasure 1), ‖h y‖ ≤ Ch :=
    Filter.Eventually.of_forall fun y => by simpa [Real.norm_eq_abs] using hh y
  have hKhint : Integrable (fun y => K y * h y) (intervalMeasure 1) :=
    hKint.mul_bdd hh_meas hbdd
  have hmean0 : (∫ y, K y ∂(intervalMeasure 1)) = 0 :=
    intervalNeumannFullKernel_secondDeriv_integral_zero ht x
  have hsub : (∫ y, K y * h y ∂(intervalMeasure 1)) =
      ∫ y, K y * (h y - h x) ∂(intervalMeasure 1) := by
    have hxint : Integrable (fun y => K y * h x) (intervalMeasure 1) :=
      hKint.mul_const (h x)
    rw [show (fun y => K y * (h y - h x)) =
        (fun y => K y * h y - K y * h x) by
          funext y
          ring,
      MeasureTheory.integral_sub hKhint hxint,
      show (fun y => K y * h x) = (fun y => h x * K y) by
        funext y
        ring,
      MeasureTheory.integral_const_mul, hmean0, mul_zero, sub_zero]
  rw [hsub]
  have hpt : ∀ y ∈ Set.Ioo (0 : ℝ) 1,
      ‖K y * (h y - h x)‖ ≤ Hh * (|K y| * |x - y| ^ theta) := by
    intro y hy
    rw [Real.norm_eq_abs, abs_mul]
    have hhy := hHh y hy x hx
    rw [abs_sub_comm y x] at hhy
    calc
      |K y| * |h y - h x| ≤ |K y| * (Hh * |x - y| ^ theta) :=
        mul_le_mul_of_nonneg_left hhy (abs_nonneg _)
      _ = Hh * (|K y| * |x - y| ^ theta) := by ring
  have hweight_int : Integrable
      (fun y => |K y| * |x - y| ^ theta) (intervalMeasure 1) := by
    simp only [intervalMeasure, intervalSet]
    exact (hKcont.abs.mul (((continuous_abs.comp (by fun_prop)).rpow_const
      (fun _ => Or.inr htheta0.le)).continuousOn)).integrableOn_Icc
  have hne0 : ∀ᵐ y : ℝ ∂volume, y ≠ 0 := by
    rw [ae_iff]
    simp only [not_not, Set.ofPred_eq_eq_singleton]
    exact Real.volume_singleton
  have hne1 : ∀ᵐ y : ℝ ∂volume, y ≠ 1 := by
    rw [ae_iff]
    simp only [not_not, Set.ofPred_eq_eq_singleton]
    exact Real.volume_singleton
  calc
    |∫ y, K y * (h y - h x) ∂(intervalMeasure 1)|
        ≤ ∫ y, ‖K y * (h y - h x)‖ ∂(intervalMeasure 1) := by
          rw [← Real.norm_eq_abs]
          exact norm_integral_le_integral_norm _
    _ ≤ ∫ y, Hh * (|K y| * |x - y| ^ theta) ∂(intervalMeasure 1) := by
      refine MeasureTheory.integral_mono_of_nonneg
        (Filter.Eventually.of_forall fun y => norm_nonneg _)
        (hweight_int.const_mul Hh) ?_
      simp only [intervalMeasure, intervalSet]
      refine (ae_restrict_iff' measurableSet_Icc).mpr ?_
      filter_upwards [hne0, hne1] with y hy0 hy1 hy
      exact hpt y ⟨lt_of_le_of_ne hy.1 hy0.symm, lt_of_le_of_ne hy.2 hy1⟩
    _ = Hh * ∫ y, |K y| * |x - y| ^ theta ∂(intervalMeasure 1) :=
      MeasureTheory.integral_const_mul _ _
    _ ≤ Hh * (weightedHeatHessConst theta * t ^ (-1 + theta / 2 : ℝ)) := by
      refine mul_le_mul_of_nonneg_left ?_ hHh_nn
      have hcv :
          (∫ y, |K y| * |x - y| ^ theta ∂(intervalMeasure 1)) =
            ∫ y in (0 : ℝ)..1, |K y| * |x - y| ^ theta := by
        simp only [intervalMeasure, intervalSet]
        rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
          ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
      rw [hcv, hK]
      exact intervalNeumannFullKernel_secondDeriv_weighted_mass
        ht htheta0 htheta1 hxIcc
    _ = weightedHeatHessConst theta * t ^ (-1 + theta / 2 : ℝ) * Hh := by ring
end Chemotaxis.IntervalNeumannFullKernel
end
end


