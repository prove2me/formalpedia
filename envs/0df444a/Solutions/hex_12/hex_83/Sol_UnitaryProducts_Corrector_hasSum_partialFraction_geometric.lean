-- Prove2me | solution 1 for UnitaryProducts.Corrector.hasSum_partialFraction_geometric
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T15:04:48.59536+00:00
-- url     : https://prove2.me/submissions/8293041e-06bc-4a0a-900c-0846ed9a5629

module
public import Mathlib
public import Definitions.hex_e1.hex_1c.Def_UnitaryProducts_Corrector_PartialFractions

set_option autoImplicit true
@[expose] public section
public section
open Real
open scoped BigOperators
noncomputable section
open UnitaryProducts UnitaryProducts.Corrector
namespace UnitaryProducts.Corrector
theorem _root_.solution {x b : ℝ} (hb : 0 < b) (hx : |x| < b) :
    HasSum (fun k : ℕ ↦ 2 / b ^ (2 * k + 2) * x ^ (2 * k))
      (2 / (b ^ 2 - x ^ 2)) := by
  have hr : |x / b| < 1 := by
    rw [abs_div, abs_of_pos hb]
    exact (div_lt_one hb).mpr hx
  have hr2 : (x / b) ^ 2 < 1 := by
    simpa only [one_pow, sq_abs] using pow_lt_pow_left₀ hr (abs_nonneg (x / b)) (by decide : 2 ≠ 0)
  have hs := (hasSum_geometric_of_lt_one (sq_nonneg (x / b)) hr2).mul_left (2 / b ^ 2)
  have ht (k : ℕ) : 2 / b ^ 2 * ((x / b) ^ 2) ^ k =
      2 / b ^ (2 * k + 2) * x ^ (2 * k) := by
    rw [← pow_mul, div_pow, pow_add]
    ring
  have he : 2 / b ^ 2 * (1 - (x / b) ^ 2)⁻¹ = 2 / (b ^ 2 - x ^ 2) := by
    rw [div_pow, one_sub_div (pow_ne_zero _ hb.ne'), inv_div]
    field_simp
  exact he ▸ hs.congr_fun (fun k ↦ (ht k).symm)
end UnitaryProducts.Corrector
