-- Prove2me | solution 1 for HansonWright.integral_exp_mul_sq_le_exp_linear_of_hasSubgaussianMGF_of_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:06:35.277134+00:00
-- url     : https://prove2.me/submissions/21042d32-a116-4e3f-be90-9b35ce0f42fe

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
import Theorems.hex_5b.hex_47.Thm_HansonWright_integral_exp_mul_sq_le_one_add_tail_of_hasSubgaussianMGF_of_le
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
    (h : HasSubgaussianMGF X c μ) {θ C0 : ℝ} (hθ : 0 ≤ θ)
    (hC0 : 0 < C0) (hc_le : (c : ℝ) ≤ C0)
    (hθ_half : θ * C0 * exp 1 ≤ 1 / 2) :
    ∫ ω, exp (θ * X ω ^ 2) ∂μ ≤ exp (2 * exp 1 * (θ * C0 * exp 1)) := by
  set r : ℝ := θ * C0 * exp 1 with hr_def
  have hr_nonneg : 0 ≤ r := by rw [hr_def]; positivity
  have hr_half : r ≤ 1 / 2 := by simpa [r, hr_def] using hθ_half
  have hr_lt : r < 1 := by linarith
  have hbase :=
    integral_exp_mul_sq_le_one_add_tail_of_hasSubgaussianMGF_of_le h hθ hC0 hc_le
      (by simpa [r, hr_def] using hr_lt)
  have hden_pos : 0 < 1 - r := by linarith
  have hinv_le : (1 - r)⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ hden_pos two_pos]
    linarith
  have htail :
      exp 1 * (r * (1 - r)⁻¹) ≤ 2 * exp 1 * r := by
    have hmul : r * (1 - r)⁻¹ ≤ r * 2 :=
      mul_le_mul_of_nonneg_left hinv_le hr_nonneg
    calc
      exp 1 * (r * (1 - r)⁻¹) ≤ exp 1 * (r * 2) :=
        mul_le_mul_of_nonneg_left hmul (exp_pos 1).le
      _ = 2 * exp 1 * r := by ring
  calc
    ∫ ω, exp (θ * X ω ^ 2) ∂μ
        ≤ 1 + exp 1 * (r * (1 - r)⁻¹) := by
          simpa [r, hr_def] using hbase
    _ ≤ 1 + 2 * exp 1 * r := by linarith
    _ ≤ exp (2 * exp 1 * r) := by
          simpa [add_comm] using Real.add_one_le_exp (2 * exp 1 * r)
    _ = exp (2 * exp 1 * (θ * C0 * exp 1)) := by rw [hr_def]
end HansonWright
