-- Prove2me | solution 1 for NUS.sum_sq_isub_le_two
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T01:09:51.262503+00:00
-- url     : https://prove2.me/submissions/24239420-6732-4fc9-aad1-711a9355ce3c

import Definitions.hex_2f.hex_c3.Def_NUSLean_CollisionLattice
import Mathlib.Analysis.InnerProductSpace.Orientation
import Definitions.hex_39.hex_42.Def_NUSLean_CleanRectangle

set_option autoImplicit false
open NUS
open Finset Matrix
open scoped RealInnerProductSpace
namespace NUS
theorem _root_.solution {α : Type*} [Fintype α] [DecidableEq α] (a b : α) :
    ∑ k, (((isub a b k : ℤ) : ℝ) ^ 2) ≤ 2 := by
  by_cases h : a = b
  · subst b
    simp [isub]
  · calc
      ∑ k, (((isub a b k : ℤ) : ℝ) ^ 2) =
          ∑ k, (((if k = a then 1 else 0) : ℝ) ^ 2 +
            ((if k = b then 1 else 0) : ℝ) ^ 2 -
            2 * (if k = a then 1 else 0) * (if k = b then 1 else 0)) := by
              apply Finset.sum_congr rfl
              intro k _
              simp only [isub, Pi.sub_apply, Pi.single_apply]
              push_cast
              ring
      _ = 2 := by
        have hp : ∀ k : α,
            (((if k = a then 1 else 0) : ℝ) ^ 2 +
              ((if k = b then 1 else 0) : ℝ) ^ 2 -
              2 * (if k = a then 1 else 0) * (if k = b then 1 else 0)) =
            (if k = a then 1 else 0) + (if k = b then 1 else 0) := by
          intro k
          by_cases ha : k = a
          · have hb : k ≠ b := fun e => h (ha.symm.trans e)
            simp [ha, h]
          · by_cases hb : k = b <;> simp [ha, hb, Ne.symm h]
        simp_rw [hp, Finset.sum_add_distrib]
        norm_num
      _ ≤ 2 := le_rfl
end NUS
