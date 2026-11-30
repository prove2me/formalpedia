-- Prove2me | solution 1 for HansonWright.centered_sq_cgf_le_of_hasSubgaussianMGF_of_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:07:24.60049+00:00
-- url     : https://prove2.me/submissions/445252de-453d-4297-9f10-ab1a79bdc7cc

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
import Theorems.hex_e1.hex_c6.Thm_HansonWright_integral_exp_centered_sq_le_exp_quadratic_nonneg
import Theorems.hex_da.hex_4c.Thm_HansonWright_integral_exp_centered_sq_le_exp_quadratic_nonpos
import Theorems.hex_7e.hex_39.Thm_HansonWright_integrable_exp_centered_sq_of_hasSubgaussianMGF_of_le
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
    (h : HasSubgaussianMGF X c μ) {θ C0 : ℝ}
    (hC0 : 0 < C0) (hc_le : (c : ℝ) ≤ C0)
    (hθ_abs : |θ| * C0 * exp 1 ≤ 1 / 2) :
    cgf (fun ω => X ω ^ 2 - ∫ ω, X ω ^ 2 ∂μ) μ θ ≤
      2 * exp 1 * (θ * C0 * exp 1) ^ 2 := by
  have hθ_abs_lt : |θ| * C0 * exp 1 < 1 := by
    linarith
  have hint := integrable_exp_centered_sq_of_hasSubgaussianMGF_of_le h hC0 hc_le hθ_abs_lt
  have hmgf_pos :
      0 < mgf (fun ω => X ω ^ 2 - ∫ ω, X ω ^ 2 ∂μ) μ θ :=
    mgf_pos hint
  have hmgf_le :
      mgf (fun ω => X ω ^ 2 - ∫ ω, X ω ^ 2 ∂μ) μ θ ≤
        exp (2 * exp 1 * (θ * C0 * exp 1) ^ 2) := by
    rcases le_total 0 θ with hθ_nonneg | hθ_nonpos
    · have hhalf : θ * C0 * exp 1 ≤ 1 / 2 := by
        simpa [abs_of_nonneg hθ_nonneg] using hθ_abs
      simpa [mgf] using
        integral_exp_centered_sq_le_exp_quadratic_nonneg h hθ_nonneg hC0 hc_le hhalf
    · have hbound :=
        integral_exp_centered_sq_le_exp_quadratic_nonpos h hθ_nonpos hC0 hc_le
      calc
        mgf (fun ω => X ω ^ 2 - ∫ ω, X ω ^ 2 ∂μ) μ θ
            ≤ exp (2 * exp 1 * ((-θ) * C0 * exp 1) ^ 2) := by
              simpa [mgf] using hbound
        _ = exp (2 * exp 1 * (θ * C0 * exp 1) ^ 2) := by ring_nf
  calc
    cgf (fun ω => X ω ^ 2 - ∫ ω, X ω ^ 2 ∂μ) μ θ
        = log (mgf (fun ω => X ω ^ 2 - ∫ ω, X ω ^ 2 ∂μ) μ θ) := rfl
    _ ≤ log (exp (2 * exp 1 * (θ * C0 * exp 1) ^ 2)) :=
        log_le_log hmgf_pos hmgf_le
    _ = 2 * exp 1 * (θ * C0 * exp 1) ^ 2 := by rw [log_exp]
end HansonWright
