-- Prove2me | solution 1 for CatalyticNC2.stateNum_facts
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-14T09:44:38.190244+00:00
-- url     : https://prove2.me/submissions/a4d491d8-177c-4fd2-9742-d392c0661db2

import Mathlib
import Definitions.hex_13.hex_1d.Def_CatalyticNC2_Circuit
import Definitions.hex_f4.hex_44.Def_CatalyticNC2_Rounds
import Definitions.hex_81.hex_5f.Def_CatalyticNC2_Slab
import Definitions.hex_8b.hex_ee.Def_CatalyticNC2_Intervals
import Definitions.hex_a8.hex_85.Def_CatalyticNC2_Tables
import Definitions.hex_f8.hex_6c.Def_CatalyticNC2_Schedule
import Definitions.hex_ac.hex_72.Def_CatalyticNC2_Translator
import Definitions.hex_11.hex_83.Def_CatalyticNC2_SlabRecursion
import Definitions.hex_ca.hex_02.Def_CatalyticNC2_Algorithm
import Definitions.hex_55.hex_a5.Def_CatalyticNC2_Layout
import Definitions.hex_08.hex_eb.Def_CatalyticNC2_StepNum
open CatalyticNC2

namespace CatalyticNC2.Sol_stateNum_facts

/-- The number whose binary digits are the bits of `φ`, least significant first. -/
def bitsNum {b : ℕ} (φ : Fin b → Bool) : ℕ := ∑ k : Fin b, if φ k then 2 ^ k.val else 0

theorem bitsNum_succ {b : ℕ} (φ : Fin (b + 1) → Bool) :
    bitsNum φ = bitsNum (fun k : Fin b => φ k.castSucc) +
      (if φ (Fin.last b) then 2 ^ b else 0) := by
  simp [bitsNum, Fin.sum_univ_castSucc]

theorem testBit_add_bit (x n : ℕ) (c : Bool) (hx : x < 2 ^ n) (j : ℕ) :
    (x + (if c then 2 ^ n else 0)).testBit j =
      if j < n then x.testBit j else (decide (j = n) && c) := by
  cases c
  · simp only [Bool.false_eq_true, if_false, Nat.add_zero, Bool.and_false]
    split_ifs with hj
    · rfl
    · exact Nat.testBit_lt_two_pow (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by norm_num) (by omega)))
  · rw [if_pos rfl, Nat.add_comm]
    rcases lt_trichotomy j n with hj | rfl | hj
    · rw [Nat.testBit_two_pow_add_gt hj, if_pos hj]
    · rw [Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow hx]; simp
    · rw [if_neg (by omega)]
      have : (2 : ℕ) ^ (n + 1) ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) hj
      rw [Nat.testBit_lt_two_pow (by rw [pow_succ] at this; omega)]
      simp; omega

theorem testBit_bitsNum : ∀ {b : ℕ} (φ : Fin b → Bool) (j : ℕ),
    (bitsNum φ).testBit j = if h : j < b then φ ⟨j, h⟩ else false
  | 0, φ, j => by simp [bitsNum]
  | b + 1, φ, j => by
    have ih := testBit_bitsNum (fun k : Fin b => φ k.castSucc)
    have hlt : bitsNum (fun k : Fin b => φ k.castSucc) < 2 ^ b := by
      apply Nat.lt_pow_two_of_testBit
      intro i hi
      rw [ih, dif_neg (by omega)]
    rw [bitsNum_succ, testBit_add_bit _ _ _ hlt]
    by_cases hj : j < b
    · rw [if_pos hj, dif_pos (by omega), ih, dif_pos hj]; rfl
    · rw [if_neg hj]
      by_cases hj' : j = b
      · subst hj'; simp; rfl
      · rw [dif_neg (by omega)]; simp [hj']

theorem bitsNum_lt {b : ℕ} (φ : Fin b → Bool) : bitsNum φ < 2 ^ b := by
  apply Nat.lt_pow_two_of_testBit
  intro i hi
  rw [testBit_bitsNum, dif_neg (by omega)]

theorem bitsNum_inj {b : ℕ} : Function.Injective (bitsNum (b := b)) := by
  intro φ ψ h
  funext k
  have := congrArg (fun m => m.testBit k.val) h
  simpa [testBit_bitsNum] using this

theorem bitsNum_surj {b : ℕ} (m : ℕ) (hm : m < 2 ^ b) : ∃ φ : Fin b → Bool, bitsNum φ = m := by
  refine ⟨fun k => m.testBit k.val, Nat.eq_of_testBit_eq fun j => ?_⟩
  rw [testBit_bitsNum]
  split_ifs with hj
  · rfl
  · exact (Nat.testBit_lt_two_pow
      (lt_of_lt_of_le hm (Nat.pow_le_pow_right (by norm_num) (by omega)))).symm

theorem stateNum_eq (b : ℕ) (q : Fin (2 ^ b)) :
    stateNum b q = bitsNum ((stateEquiv b).symm q) := rfl

end CatalyticNC2.Sol_stateNum_facts

open CatalyticNC2.Sol_stateNum_facts in
theorem solution (b : ℕ) :
    (∀ q : Fin (2 ^ b), stateNum b q < 2 ^ b) ∧
    Function.Injective (stateNum b) ∧
    (∀ m, m < 2 ^ b → ∃ q : Fin (2 ^ b), stateNum b q = m) ∧
    stateNum b (stateEquiv b (fun _ => false)) = 0 ∧
    (1 ≤ b → stateNum b (stateEquiv b (fun k => decide (k.val = 0))) = 1) := by
  refine ⟨fun q => bitsNum_lt _, ?_, ?_, ?_, ?_⟩
  · intro q q' h
    exact (stateEquiv b).symm.injective (bitsNum_inj h)
  · intro m hm
    obtain ⟨φ, hφ⟩ := bitsNum_surj (b := b) m hm
    exact ⟨stateEquiv b φ, by rw [stateNum_eq, Equiv.symm_apply_apply, hφ]⟩
  · rw [stateNum_eq, Equiv.symm_apply_apply]
    simp [bitsNum]
  · intro hb
    rw [stateNum_eq, Equiv.symm_apply_apply]
    unfold bitsNum
    rw [Finset.sum_eq_single (⟨0, hb⟩ : Fin b)]
    · simp
    · intro k _ hk
      have : k.val ≠ 0 := fun h0 => hk (Fin.ext h0)
      simp [this]
    · intro h0; exact absurd (Finset.mem_univ _) h0
