-- Prove2me | solution 1 for Komlos.sum_tent_sub_sq_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T11:42:40.011636+00:00
-- url     : https://prove2.me/submissions/0ce77a26-741b-4242-96f0-e68c6937ca47

module
public import Mathlib
public import Definitions.hex_64.hex_7b.Def_Komlos_Tent
public import Theorems.hex_86.hex_12.Thm_Komlos_tent_neg
public import Theorems.hex_20.hex_e1.Thm_Komlos_tent_zero
public import Theorems.hex_48.hex_96.Thm_Komlos_sum_tent_sub_sq_le_nat
attribute [local simp] Komlos.tent_neg
attribute [local simp] Komlos.tent_zero

set_option autoImplicit true
@[expose] public section
public section
open Komlos
open Finset
namespace Komlos
theorem _root_.solution (M : ℕ) (m : ℤ) (s : Finset ℤ) :
    ∑ j ∈ s, (tent M j - tent M (j - m)) ^ 2 ≤ 2 * M * (m : ℝ) ^ 2 := by
  obtain ⟨k, rfl | rfl⟩ := Int.eq_nat_or_neg m
  · simpa using sum_tent_sub_sq_le_nat M k s
  · convert sum_tent_sub_sq_le_nat M k (s.map (Equiv.addRight (k : ℤ)).toEmbedding) using 1
    · rw [sum_map]
      congr with j
      simp [sub_sq_comm (tent M j)]
    · simp
end Komlos
