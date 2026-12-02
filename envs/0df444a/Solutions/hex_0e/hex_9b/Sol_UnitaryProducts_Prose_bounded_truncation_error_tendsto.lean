-- Prove2me | solution 1 for UnitaryProducts.Prose.bounded_truncation_error_tendsto
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:05:01.183151+00:00
-- url     : https://prove2.me/submissions/252c2521-f16b-4e7d-9900-157c4c16f3b3

module
public import Definitions.hex_a7.hex_60.Def_UnitaryProducts_Paper_OneVariable
public import Definitions.hex_26.hex_5d.Def_UnitaryProducts_Approximation_JRSComparison
public import Definitions.hex_77.hex_5e.Def_UnitaryProducts_Prose_FineSteps
public import Theorems.hex_c6.hex_97.Thm_UnitaryProducts_inverseLevelTime_last
public import Theorems.hex_b6.hex_33.Thm_UnitaryProducts_inverseLevelTime_zero
public import Theorems.hex_6f.hex_fd.Thm_UnitaryProducts_variationGauge_self
attribute [local simp] UnitaryProducts.inverseLevelTime_last
attribute [local simp] UnitaryProducts.inverseLevelTime_zero
attribute [local simp] UnitaryProducts.variationGauge_self



set_option autoImplicit true
@[expose] public section
public section
open scoped Matrix.Norms.L2Operator Topology ENNReal
open Set MeasureTheory Filter
open UnitaryProducts UnitaryProducts.Prose
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
namespace UnitaryProducts.Prose
theorem _root_.solution (σ : ℕ → ℕ) (S : ℕ) (hσ : ∀ k, σ k ≤ S) :
    Tendsto (fun k : ℕ ↦ Real.sqrt 2 * σ k * ((2 : ℝ) ^ k)⁻¹) atTop (𝓝 0) := by
  apply squeeze_zero (g := fun k : ℕ ↦ Real.sqrt 2 * S * ((2 : ℝ) ^ k)⁻¹)
    (fun _ ↦ by positivity)
    (fun k ↦ mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (by exact_mod_cast hσ k) (Real.sqrt_nonneg 2))
      (by positivity))
  simpa using (tendsto_inv_atTop_zero.comp
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2))).const_mul
      (Real.sqrt 2 * S)
end UnitaryProducts.Prose
