-- Prove2me | solution 1 for UnitaryProducts.Corrector.frameCoeff_series_eq_cot
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T15:24:28.381764+00:00
-- url     : https://prove2.me/submissions/f7fb4144-66a3-4d1f-8336-1ef4ef7d56a3

module
public import Mathlib
public import Definitions.hex_e1.hex_1c.Def_UnitaryProducts_Corrector_PartialFractions
public import Theorems.hex_e9.hex_c9.Thm_UnitaryProducts_Corrector_frameCoeff_power_eq_partialFractions
public import Theorems.hex_1b.hex_ca.Thm_UnitaryProducts_Corrector_cot_form_eq_partialFractions

set_option autoImplicit true
@[expose] public section
public section
open Real
open scoped BigOperators
noncomputable section
open UnitaryProducts UnitaryProducts.Corrector
namespace UnitaryProducts.Corrector
theorem _root_.solution {x : ℝ} (hx0 : x ≠ 0) (hx : |x| < 2 * π) :
    (∑' n : ℕ, frameCoeff n * x ^ n) = (1 - (x / 2) * Real.cot (x / 2)) / x ^ 2 := by
  have hn (n : ℤ) : x ≠ 2 * π * n := by
    by_cases hzero : n = 0
    · simpa only [hzero, Int.cast_zero, mul_zero] using hx0
    · rintro rfl
      have h1 : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hzero
      rw [abs_mul, abs_of_pos Real.two_pi_pos] at hx
      exact hx.not_ge (le_mul_of_one_le_right Real.two_pi_pos.le h1)
  rw [cot_form_eq_partialFractions hn, frameCoeff_power_eq_partialFractions hx,
    tsum_pnat_eq_tsum_succ (f := fun n : ℕ ↦ 2 / (4 * π ^ 2 * (n : ℝ) ^ 2 - x ^ 2))]
  apply tsum_congr
  intro m
  push_cast
  congr 2
  ring
end UnitaryProducts.Corrector
