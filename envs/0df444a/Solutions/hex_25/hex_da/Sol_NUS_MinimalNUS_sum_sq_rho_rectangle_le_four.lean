-- Prove2me | solution 1 for NUS.MinimalNUS.sum_sq_rho_rectangle_le_four
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T01:21:04.419496+00:00
-- url     : https://prove2.me/submissions/0422f034-38fe-481f-9c1b-e3c0b808f32f

import Definitions.hex_2f.hex_c3.Def_NUSLean_CollisionLattice
import Mathlib.Analysis.InnerProductSpace.Orientation
import Definitions.hex_39.hex_42.Def_NUSLean_CleanRectangle
import Theorems.hex_0b.hex_8c.Thm_NUS_isub_ne_zero_support
import Theorems.hex_35.hex_f7.Thm_NUS_sum_sq_isub_le_two
import Theorems.hex_71.hex_d3.Thm_NUS_MinimalNUS_rho_eq_isub_add_isub

set_option autoImplicit false
open NUS
open Finset Matrix
open scoped RealInnerProductSpace
open NUS.MinimalNUS
variable {p n : ℕ}
namespace NUS.MinimalNUS
theorem _root_.solution (S : MinimalNUS p n) (P : S.Pairing)
    {X Y : Finset (Fin n)} (hXY : Disjoint X Y)
    (hinv : ∀ t ∈ rectangle X Y, P.μ t ∈ rectangle X Y)
    (t : ↑(rectangle X Y)) :
    ∑ k, (((S.rho P t.1 k : ℤ) : ℝ) ^ 2) ≤ 4 := by
  classical
  obtain ⟨i, hi, j, hj, ht⟩ := t.2
  obtain ⟨i', hi', j', hj', hEq⟩ := hinv s(i, j) ⟨i, hi, j, hj, rfl⟩
  rw [ht, rho_eq_isub_add_isub S P hEq]
  have hcross : ∀ k, (isub i i' k : ℝ) * (isub j j' k : ℝ) = 0 := by
    intro k
    by_cases hx : isub i i' k = 0
    · simp [hx]
    by_cases hy : isub j j' k = 0
    · simp [hy]
    obtain hik | hik := isub_ne_zero_support hx
    <;> obtain hjk | hjk := isub_ne_zero_support hy
    all_goals
      have hkX : k ∈ X := by first | simpa [hik] using hi | simpa [hik] using hi'
      have hkY : k ∈ Y := by first | simpa [hjk] using hj | simpa [hjk] using hj'
      exact (Finset.disjoint_left.mp hXY hkX hkY).elim
  calc
    ∑ k, (((isub i i' k + isub j j' k : ℤ) : ℝ) ^ 2) =
        (∑ k, (((isub i i' k : ℤ) : ℝ) ^ 2)) +
          ∑ k, (((isub j j' k : ℤ) : ℝ) ^ 2) := by
            rw [← Finset.sum_add_distrib]
            apply Finset.sum_congr rfl
            intro k _
            push_cast
            rw [add_sq]
            nlinarith [hcross k]
    _ ≤ 2 + 2 := add_le_add (sum_sq_isub_le_two i i') (sum_sq_isub_le_two j j')
    _ = 4 := by norm_num
end NUS.MinimalNUS
