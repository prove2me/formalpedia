-- Prove2me | solution 1 for HansonWright.integral_fourth_le_of_hasSubgaussianMGF_of_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:06:01.814125+00:00
-- url     : https://prove2.me/submissions/0742abaf-d0f8-4744-9497-e5d207b2cb6f

import Definitions.hex_fc.hex_00.Def_SLT_SubGaussian
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.InnerProductSpace.SingularValues
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner
import Definitions.hex_20.hex_0e.Def_SLT_HansonWright
import Theorems.hex_87.hex_4e.Thm_HansonWright_randomVector_apply
import Theorems.hex_64.hex_79.Thm_HansonWright_coordinateMask_apply
import Theorems.hex_a1.hex_cb.Thm_HansonWright_subtypeMask_apply
import Theorems.hex_cd.hex_14.Thm_HansonWright_integral_exp_sq_series_term_le_of_hasSubgaussianMGF_of_le
attribute [local simp] HansonWright.randomVector_apply
attribute [local simp] HansonWright.coordinateMask_apply
attribute [local simp] HansonWright.subtypeMask_apply

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real
open scoped BigOperators NNReal
noncomputable section
open HansonWright
variable {Ω : Type*} [MeasurableSpace Ω]
namespace HansonWright
theorem _root_.solution {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → ℝ} {c : ℝ≥0}
    (h : HasSubgaussianMGF X c μ) {C0 : ℝ}
    (hC0 : 0 < C0) (hc_le : (c : ℝ) ≤ C0) :
    ∫ ω, X ω ^ 4 ∂μ ≤ 2 * exp 1 * (C0 * exp 1) ^ 2 := by
  have hterm :=
    integral_exp_sq_series_term_le_of_hasSubgaussianMGF_of_le h
      (θ := 1) (C0 := C0) (by norm_num) hC0 hc_le 2
  have hfac : (Nat.factorial 2 : ℝ) = 2 := by norm_num
  have hterm' : ∫ ω, X ω ^ 4 / 2 ∂μ ≤ exp 1 * (C0 * exp 1) ^ 2 := by
    simpa [hfac, pow_succ] using hterm
  have hscale : ∫ ω, X ω ^ 4 / 2 ∂μ = (1 / 2 : ℝ) * ∫ ω, X ω ^ 4 ∂μ := by
    calc
      ∫ ω, X ω ^ 4 / 2 ∂μ = ∫ ω, (1 / 2 : ℝ) * X ω ^ 4 ∂μ := by
        apply integral_congr_ae
        filter_upwards with ω
        ring
      _ = (1 / 2 : ℝ) * ∫ ω, X ω ^ 4 ∂μ := by rw [integral_const_mul]
  rw [hscale] at hterm'
  nlinarith
end HansonWright
