-- Prove2me | solution 1 for UpperTheory.Zero.LLC.CharacterSumPairs.two_bd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T01:02:27.926364+00:00
-- url     : https://prove2.me/submissions/0e1c69d2-d789-45dc-b1f0-6167b4593865

import Mathlib
import Definitions.hex_bb.hex_54.Def_Development_AutomorphicArithmetic_Foundations_LocalLanglands_LocalCentralUnits_PinNum
import Theorems.hex_7f.hex_8b.Thm_UpperTheory_Zero_LLC_CharacterSumPairs_big
import Theorems.hex_f0.hex_99.Thm_UpperTheory_Zero_LLC_CharacterSumPairs_bd_two
import Theorems.hex_82.hex_51.Thm_UpperTheory_Zero_LLC_CharacterSumPairs_bd_three
import Theorems.hex_1b.hex_92.Thm_UpperTheory_Zero_LLC_CharacterSumPairs_bd_four
import Theorems.hex_1b.hex_1c.Thm_UpperTheory_Zero_LLC_CharacterSumPairs_bd_five
import Theorems.hex_13.hex_8c.Thm_UpperTheory_Zero_LLC_CharacterSumPairs_bd_six
import Theorems.hex_f4.hex_62.Thm_UpperTheory_Zero_LLC_CharacterSumPairs_bd_seven
import Theorems.hex_2e.hex_b9.Thm_UpperTheory_Zero_LLC_CharacterSumPairs_bd_eight
import Theorems.hex_d1.hex_d1.Thm_UpperTheory_Zero_LLC_CharacterSumPairs_bd_nine
import Theorems.hex_6b.hex_74.Thm_UpperTheory_Zero_LLC_CharacterSumPairs_bd_ten
import Theorems.hex_4e.hex_38.Thm_UpperTheory_Zero_LLC_CharacterSumPairs_bd_eleven
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
open Finset
namespace UpperTheory.Zero.LLC.CharacterSumPairs
private theorem cast_pred (h c k : ℕ) (hc : 1 ≤ c) : (((h + c) ^ k - 1 : ℕ) : ℤ) = ((h : ℤ) + c) ^ k - 1 := by
  have h1 : 1 ≤ (h + c) ^ k := Nat.one_le_pow _ _ (by omega)
  rw [Nat.cast_sub h1, Nat.cast_pow, Nat.cast_add, Nat.cast_one]
private theorem cast_pred1 (h c : ℕ) (hc : 1 ≤ c) : (((h + c) - 1 : ℕ) : ℤ) = ((h : ℤ) + c) - 1 := by
  rw [Nat.cast_sub (by omega : 1 ≤ h + c), Nat.cast_add, Nat.cast_one]
private theorem t2 (h : ℕ) : 2 * 2 * bd (h + 4) 2 + 1 < (h + 4) ^ 2 := by
  rw [bd_two]
  have e0 := cast_pred1 h 4 (by norm_num)
  have key : ((2 * 2 * ((h + 4 - 1)) + 1 : ℕ) : ℤ) < (((h + 4) ^ 2 : ℕ) : ℤ) := by
    rw [Nat.cast_add, Nat.cast_mul, e0]
    push_cast
    rw [← sub_pos]
    ring_nf
    positivity
  exact Nat.cast_lt.mp key
private theorem t3 (h : ℕ) : 2 * 3 * bd (h + 2) 3 + 1 < (h + 2) ^ 3 := by
  rw [bd_three]
  have e0 := cast_pred1 h 2 (by norm_num)
  have key : ((2 * 3 * ((h + 2 - 1)) + 1 : ℕ) : ℤ) < (((h + 2) ^ 3 : ℕ) : ℤ) := by
    rw [Nat.cast_add, Nat.cast_mul, e0]
    push_cast
    rw [← sub_pos]
    ring_nf
    positivity
  exact Nat.cast_lt.mp key
private theorem t4 (h : ℕ) : 2 * 4 * bd (h + 3) 4 + 1 < (h + 3) ^ 4 := by
  rw [bd_four]
  have e0 := cast_pred h 3 2 (by norm_num)
  have key : ((2 * 4 * (((h + 3) ^ 2 - 1)) + 1 : ℕ) : ℤ) < (((h + 3) ^ 4 : ℕ) : ℤ) := by
    rw [Nat.cast_add, Nat.cast_mul, e0]
    push_cast
    rw [← sub_pos]
    ring_nf
    positivity
  exact Nat.cast_lt.mp key
private theorem t5 (h : ℕ) : 2 * 5 * bd (h + 2) 5 + 1 < (h + 2) ^ 5 := by
  rw [bd_five]
  have e0 := cast_pred1 h 2 (by norm_num)
  have key : ((2 * 5 * ((h + 2 - 1)) + 1 : ℕ) : ℤ) < (((h + 2) ^ 5 : ℕ) : ℤ) := by
    rw [Nat.cast_add, Nat.cast_mul, e0]
    push_cast
    rw [← sub_pos]
    ring_nf
    positivity
  exact Nat.cast_lt.mp key
private theorem t6 (h : ℕ) : 2 * 6 * bd (h + 3) 6 + 1 < (h + 3) ^ 6 := by
  rw [bd_six]
  have e0 := cast_pred h 3 3 (by norm_num)
  have e1 := cast_pred h 3 2 (by norm_num)
  have key : ((2 * 6 * (((h + 3) ^ 3 - 1) + ((h + 3) ^ 2 - 1)) + 1 : ℕ) : ℤ) < (((h + 3) ^ 6 : ℕ) : ℤ) := by
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_add, e0, e1]
    push_cast
    rw [← sub_pos]
    ring_nf
    positivity
  exact Nat.cast_lt.mp key
private theorem t7 (h : ℕ) : 2 * 7 * bd (h + 2) 7 + 1 < (h + 2) ^ 7 := by
  rw [bd_seven]
  have e0 := cast_pred1 h 2 (by norm_num)
  have key : ((2 * 7 * ((h + 2 - 1)) + 1 : ℕ) : ℤ) < (((h + 2) ^ 7 : ℕ) : ℤ) := by
    rw [Nat.cast_add, Nat.cast_mul, e0]
    push_cast
    rw [← sub_pos]
    ring_nf
    positivity
  exact Nat.cast_lt.mp key
private theorem t8 (h : ℕ) : 2 * 8 * bd (h + 2) 8 + 1 < (h + 2) ^ 8 := by
  rw [bd_eight]
  have e0 := cast_pred h 2 4 (by norm_num)
  have key : ((2 * 8 * (((h + 2) ^ 4 - 1)) + 1 : ℕ) : ℤ) < (((h + 2) ^ 8 : ℕ) : ℤ) := by
    rw [Nat.cast_add, Nat.cast_mul, e0]
    push_cast
    rw [← sub_pos]
    ring_nf
    positivity
  exact Nat.cast_lt.mp key
private theorem t9 (h : ℕ) : 2 * 9 * bd (h + 2) 9 + 1 < (h + 2) ^ 9 := by
  rw [bd_nine]
  have e0 := cast_pred h 2 3 (by norm_num)
  have key : ((2 * 9 * (((h + 2) ^ 3 - 1)) + 1 : ℕ) : ℤ) < (((h + 2) ^ 9 : ℕ) : ℤ) := by
    rw [Nat.cast_add, Nat.cast_mul, e0]
    push_cast
    rw [← sub_pos]
    ring_nf
    positivity
  exact Nat.cast_lt.mp key
private theorem t10 (h : ℕ) : 2 * 10 * bd (h + 2) 10 + 1 < (h + 2) ^ 10 := by
  rw [bd_ten]
  have e0 := cast_pred h 2 5 (by norm_num)
  have e1 := cast_pred h 2 2 (by norm_num)
  have key : ((2 * 10 * (((h + 2) ^ 5 - 1) + ((h + 2) ^ 2 - 1)) + 1 : ℕ) : ℤ) < (((h + 2) ^ 10 : ℕ) : ℤ) := by
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_add, e0, e1]
    push_cast
    rw [← sub_pos]
    ring_nf
    positivity
  exact Nat.cast_lt.mp key
private theorem t11 (h : ℕ) : 2 * 11 * bd (h + 2) 11 + 1 < (h + 2) ^ 11 := by
  rw [bd_eleven]
  have e0 := cast_pred1 h 2 (by norm_num)
  have key : ((2 * 11 * ((h + 2 - 1)) + 1 : ℕ) : ℤ) < (((h + 2) ^ 11 : ℕ) : ℤ) := by
    rw [Nat.cast_add, Nat.cast_mul, e0]
    push_cast
    rw [← sub_pos]
    ring_nf
    positivity
  exact Nat.cast_lt.mp key
end UpperTheory.Zero.LLC.CharacterSumPairs
end

set_option autoImplicit false
open Finset
open UpperTheory UpperTheory.Zero UpperTheory.Zero.LLC UpperTheory.Zero.LLC.CharacterSumPairs
namespace UpperTheory.Zero.LLC.CharacterSumPairs
theorem _root_.solution (g n : ℕ) (hg : 2 ≤ g) (hn : 0 < n)
    (hex : ¬ ((g = 2 ∧ n = 2) ∨ (g = 3 ∧ n = 2) ∨ (g = 2 ∧ n = 4) ∨ (g = 2 ∧ n = 6))) :
    2 * n * bd g n + 1 < g ^ n := by
  rcases le_or_gt 12 n with h12 | h12
  · exact big g n hg h12
  · interval_cases n
    · simp [bd]
      omega
    · obtain ⟨k, rfl⟩ : ∃ k, g = k + 4 := ⟨g - 4, by omega⟩
      exact t2 k
    · obtain ⟨k, rfl⟩ : ∃ k, g = k + 2 := ⟨g - 2, by omega⟩
      exact t3 k
    · obtain ⟨k, rfl⟩ : ∃ k, g = k + 3 := ⟨g - 3, by omega⟩
      exact t4 k
    · obtain ⟨k, rfl⟩ : ∃ k, g = k + 2 := ⟨g - 2, by omega⟩
      exact t5 k
    · obtain ⟨k, rfl⟩ : ∃ k, g = k + 3 := ⟨g - 3, by omega⟩
      exact t6 k
    · obtain ⟨k, rfl⟩ : ∃ k, g = k + 2 := ⟨g - 2, by omega⟩
      exact t7 k
    · obtain ⟨k, rfl⟩ : ∃ k, g = k + 2 := ⟨g - 2, by omega⟩
      exact t8 k
    · obtain ⟨k, rfl⟩ : ∃ k, g = k + 2 := ⟨g - 2, by omega⟩
      exact t9 k
    · obtain ⟨k, rfl⟩ : ∃ k, g = k + 2 := ⟨g - 2, by omega⟩
      exact t10 k
    · obtain ⟨k, rfl⟩ : ∃ k, g = k + 2 := ⟨g - 2, by omega⟩
      exact t11 k
end UpperTheory.Zero.LLC.CharacterSumPairs
