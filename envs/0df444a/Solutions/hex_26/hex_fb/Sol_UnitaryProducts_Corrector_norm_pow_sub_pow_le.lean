-- Prove2me | solution 1 for UnitaryProducts.Corrector.norm_pow_sub_pow_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T15:21:58.356158+00:00
-- url     : https://prove2.me/submissions/5df588bc-fbb8-4699-94df-bdcc38812470

module
public import Mathlib
public import Definitions.hex_73.hex_71.Def_UnitaryProducts_Evolution_Simulation
public import Theorems.hex_ec.hex_52.Thm_UnitaryProducts_Paper_UnitStepsProse_pow_sub_pow_sum

set_option autoImplicit true
@[expose] public section
public section
open scoped BigOperators
open UnitaryProducts UnitaryProducts.Corrector
variable {A : Type*} [NormedRing A] [NormOneClass A]
namespace UnitaryProducts.Corrector
theorem _root_.solution {a b : A} {r : ℝ} (ha : ‖a‖ ≤ r) (hb : ‖b‖ ≤ r) (n : ℕ) :
    ‖a ^ n - b ^ n‖ ≤ n * r ^ (n - 1) * ‖a - b‖ := by
  rw [UnitaryProducts.Paper.UnitStepsProse.pow_sub_pow_sum]
  calc
    _ ≤ ∑ k ∈ Finset.range n, ‖a ^ k * (a - b) * b ^ (n - 1 - k)‖ :=
      norm_sum_le _ _
    _ ≤ ∑ k ∈ Finset.range n, r ^ k * ‖a - b‖ * r ^ (n - 1 - k) := by
      apply Finset.sum_le_sum
      intro k _
      have hleft := (norm_pow_le a k).trans
        (pow_le_pow_left₀ (norm_nonneg a) ha k)
      have hright := (norm_pow_le b (n - 1 - k)).trans
        (pow_le_pow_left₀ (norm_nonneg b) hb (n - 1 - k))
      exact norm_mul_le_of_le (norm_mul_le_of_le hleft le_rfl) hright
    _ = (∑ k ∈ Finset.range n, r ^ k * r ^ (n - 1 - k)) * ‖a - b‖ := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro k _
      ring
    _ = _ := by rw [geom_sum₂_self]
end UnitaryProducts.Corrector
