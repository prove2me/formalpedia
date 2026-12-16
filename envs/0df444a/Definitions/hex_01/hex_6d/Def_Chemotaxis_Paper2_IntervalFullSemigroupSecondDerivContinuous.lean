-- Prove2me | Definitions.hex_01.hex_6d.Def_Chemotaxis_Paper2_IntervalFullSemigroupSecondDerivContinuous
-- name    : Chemotaxis_Paper2_IntervalFullSemigroupSecondDerivContinuous
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T22:20:54.585424+00:00
-- url     : https://prove2.me/theorems/016d5e7e-7677-55dc-83dd-0be8ef8db4e3
-- title:
--   Continuity of spatial derivatives of the Neumann heat operator
-- statement:
--   Fix $t>0$. For data $f$ that are almost everywhere strongly measurable for Lebesgue measure restricted to $[0,1]$ and satisfy $|f(y)|\le C$ for every $y\in\mathbb R$, the function $x\mapsto\partial_x(S(t)f)(x)$ is continuous on $\mathbb R$. For each $y\in\mathbb R$, the full Neumann kernel $K$ satisfies
--   $$
--   x\mapsto\partial_x^2K(t,x,y)\quad\text{is continuous on }[0,1].
--   $$
--   If $f$ is integrable for the restricted measure and satisfies the same pointwise bound, then $x\mapsto\partial_x^2(S(t)f)(x)$ is continuous on $[0,1]$.
--
--   These facts distinguish global continuity of the first derivative from continuity of the second derivative on the closed physical interval. The second-derivative conclusion does not require continuous data.
-- source:
--   Chemotaxis/Paper2/IntervalFullSemigroupSecondDerivContinuous.lean, lines 19-131, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_ab.hex_b7.Def_Chemotaxis_PDE_Interval_IntervalFullKernelSecondDerivLinfty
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
open MeasureTheory Filter
open scoped Topology
noncomputable section
namespace Chemotaxis.IntervalNeumannFullKernel
open Chemotaxis.IntervalDomain (intervalMeasure intervalMeasure_univ_lt_top)
/-- The first spatial derivative of a positive-time full semigroup profile is
continuous on all of `ℝ` for bounded measurable data. -/
theorem intervalFullSemigroupOperator_deriv_continuous_of_bounded
    {t : ℝ} (ht : 0 < t) {f : ℝ → ℝ}
    (hf_meas : AEStronglyMeasurable f (intervalMeasure 1))
    {C : ℝ} (hf_bound : ∀ y, |f y| ≤ C) :
    Continuous
      (fun x : ℝ ↦ deriv
        (fun z ↦ intervalFullSemigroupOperator t f z) x) := by
  rw [continuous_iff_continuousAt]
  intro x
  exact (intervalFullSemigroupOperator_hasDerivAt_deriv_fst
    ht hf_meas hf_bound x).continuousAt
/-- For fixed `y`, the full-kernel Hessian is continuous in its first spatial
variable on the physical interval. -/
theorem continuousOn_secondDeriv_intervalNeumannFullKernel_fst_in_x
    {t : ℝ} (ht : 0 < t) (y : ℝ) :
    ContinuousOn
      (fun x : ℝ ↦ deriv (fun z ↦ deriv
        (fun w ↦ intervalNeumannFullKernel t w y) z) x)
      (Set.Icc (0 : ℝ) 1) := by
  have hcd := continuous_secondDeriv_heatKernel ht
  have hfun :
      (fun x : ℝ ↦ deriv (fun z ↦ deriv
        (fun w ↦ intervalNeumannFullKernel t w y) z) x) =
      fun x : ℝ ↦
        (∑' k : ℤ, deriv (fun z ↦ deriv (fun w ↦ heatKernel t w) z)
          (x - y + 2 * (k : ℝ))) +
        (∑' k : ℤ, deriv (fun z ↦ deriv (fun w ↦ heatKernel t w) z)
          (x + y + 2 * (k : ℝ))) := by
    funext x
    exact (hasDerivAt_deriv_intervalNeumannFullKernel_fst ht x y).deriv
  rw [hfun]
  refine ContinuousOn.add ?_ ?_
  · refine continuousOn_tsum
      (fun k ↦ (hcd.comp (by fun_prop)).continuousOn)
      (summable_heatHessWindowBound ht (-y) 1) (fun k x hx ↦ ?_)
    rw [Real.norm_eq_abs]
    refine abs_secondDeriv_heatKernel_le_windowShift ht (-y) 1 k ?_
    rw [show x - y + 2 * (k : ℝ) - (-y + 2 * (k : ℝ)) = x by ring]
    exact abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
  · refine continuousOn_tsum
      (fun k ↦ (hcd.comp (by fun_prop)).continuousOn)
      (summable_heatHessWindowBound ht y 1) (fun k x hx ↦ ?_)
    rw [Real.norm_eq_abs]
    refine abs_secondDeriv_heatKernel_le_windowShift ht y 1 k ?_
    rw [show x + y + 2 * (k : ℝ) - (y + 2 * (k : ℝ)) = x by ring]
    exact abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
/-- Bounded measurable source data already suffice for continuity of the
semigroup Hessian on `[0,1]`. -/
theorem intervalFullSemigroupOperator_secondDeriv_continuousOn_Icc_of_bounded
    {t : ℝ} (ht : 0 < t) {f : ℝ → ℝ}
    (hf_int : Integrable f (intervalMeasure 1))
    {C : ℝ} (hf_bound : ∀ y, |f y| ≤ C) :
    ContinuousOn
      (fun x : ℝ ↦ deriv (fun z ↦ deriv
        (fun w ↦ intervalFullSemigroupOperator t f w) z) x)
      (Set.Icc (0 : ℝ) 1) := by
  have : IsFiniteMeasure (intervalMeasure 1) :=
    ⟨intervalMeasure_univ_lt_top 1⟩
  have hC : 0 ≤ C := le_trans (abs_nonneg (f 0)) (hf_bound 0)
  set B : ℝ := ∑' k : ℤ,
    (heatHessWindowBound t 0 2 k + heatHessWindowBound t 0 2 k) with hB
  have hB_nn : 0 ≤ B := by
    rw [hB]
    exact tsum_nonneg fun k ↦ by
      unfold heatHessWindowBound heatHessPointwiseBound
      positivity
  have hcont_int : ContinuousOn (fun x : ℝ ↦
      ∫ y, deriv (fun z ↦ deriv
        (fun w ↦ intervalNeumannFullKernel t w y) z) x * f y
          ∂(intervalMeasure 1)) (Set.Icc (0 : ℝ) 1) := by
    refine MeasureTheory.continuousOn_of_dominated
      (μ := intervalMeasure 1)
      (F := fun x : ℝ ↦ fun y : ℝ ↦
        deriv (fun z ↦ deriv
          (fun w ↦ intervalNeumannFullKernel t w y) z) x * f y)
      (bound := fun _ : ℝ ↦ B * C) ?hF_meas ?h_bound ?h_bound_int ?h_cont
    · intro x _hx
      exact ((continuousOn_secondDeriv_intervalNeumannFullKernel_fst ht x).aestronglyMeasurable
        measurableSet_Icc).mul hf_int.aestronglyMeasurable
    · intro x hx
      change ∀ᵐ y ∂(volume.restrict (Set.Icc (0 : ℝ) 1)),
        ‖deriv (fun z ↦ deriv
          (fun w ↦ intervalNeumannFullKernel t w y) z) x * f y‖ ≤ B * C
      rw [ae_restrict_iff' measurableSet_Icc]
      refine Filter.Eventually.of_forall fun y hy ↦ ?_
      rw [Real.norm_eq_abs, abs_mul]
      have hx_abs : |x| ≤ 1 :=
        abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
      have hy_abs : |y| ≤ 1 :=
        abs_le.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩
      have hK : |deriv (fun z ↦ deriv
          (fun w ↦ intervalNeumannFullKernel t w y) z) x| ≤ B := by
        simpa [hB] using
          (abs_secondDeriv_intervalNeumannFullKernel_fst_le_const
            ht 0 (z := x) (y := y) (by simpa using hx_abs) hy_abs)
      exact mul_le_mul hK (hf_bound y) (abs_nonneg _) hB_nn
    · exact integrable_const _
    · change ∀ᵐ y ∂(volume.restrict (Set.Icc (0 : ℝ) 1)),
        ContinuousOn (fun x : ℝ ↦
          deriv (fun z ↦ deriv
            (fun w ↦ intervalNeumannFullKernel t w y) z) x * f y)
          (Set.Icc (0 : ℝ) 1)
      rw [ae_restrict_iff' measurableSet_Icc]
      refine Filter.Eventually.of_forall fun y _hy ↦ ?_
      exact (continuousOn_secondDeriv_intervalNeumannFullKernel_fst_in_x ht y).mul
        continuousOn_const
  exact hcont_int.congr (fun x _hx ↦
    (intervalFullSemigroupOperator_hasDerivAt_deriv_fst
      ht hf_int.aestronglyMeasurable hf_bound x).deriv)
end Chemotaxis.IntervalNeumannFullKernel
end
end


