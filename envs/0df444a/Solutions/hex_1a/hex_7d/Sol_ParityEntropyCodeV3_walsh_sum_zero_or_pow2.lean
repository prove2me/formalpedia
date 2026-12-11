-- Prove2me | solution 1 for ParityEntropyCodeV3.walsh_sum_zero_or_pow2
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T13:58:45.79931+00:00
-- url     : https://prove2.me/submissions/4bb60d92-e131-4c00-a65d-f3ac57e9f739

import Definitions.hex_11.hex_05.Def_ParityEntropyCodeV3_9WDAA5
import Theorems.hex_b4.hex_0a.Thm_ParityEntropyCodeV3_shift_add_pow2_top
import Theorems.hex_bc.hex_e8.Thm_ParityEntropyCodeV3_shift_low_top
import Theorems.hex_92.hex_5d.Thm_ParityEntropyCodeV3_sumRange_congr
import Theorems.hex_ba.hex_47.Thm_ParityEntropyCodeV3_sumRange_mul_left
import Theorems.hex_5f.hex_04.Thm_ParityEntropyCodeV3_sumRange_split_pow2
import Theorems.hex_4e.hex_45.Thm_ParityEntropyCodeV3_walsh_add_pow2

open ParityEntropyCodeV3

theorem solution (n U : Nat) (hU : U < 2 ^ n) :
    sumRange (2 ^ n) (fun x => walsh n U x) = if U == 0 then ((2 ^ n : Nat) : Int) else 0 := by
  induction n generalizing U with
  | zero =>
    have h0 : U = 0 := by omega
    subst h0
    simp [sumRange, walsh]
  | succ k ih =>
    rw [sumRange_split_pow2]
    have hlow : sumRange (2 ^ k) (fun x => walsh (k + 1) U x) =
        sumRange (2 ^ k) (fun x => walsh k U x) := by
      apply sumRange_congr
      intro x hx
      simp only [walsh]
      have h0 : (x >>> k) % 2 = 0 := shift_low_top k x hx
      unfold spinBit
      simp [h0]
    have hhigh : sumRange (2 ^ k) (fun x => walsh (k + 1) U (x + 2 ^ k)) =
        (if (U >>> k) % 2 == 1 then -1 else 1) * sumRange (2 ^ k) (fun x => walsh k U x) := by
      rw [← sumRange_mul_left]
      apply sumRange_congr
      intro x hx
      simp only [walsh]
      rw [walsh_add_pow2]
      have h1 : ((x + 2 ^ k) >>> k) % 2 = 1 := shift_add_pow2_top k x hx
      unfold spinBit
      by_cases hUk : (U >>> k) % 2 = 1
      · simp [hUk, h1]
      · have hUk0 : (U >>> k) % 2 = 0 := by omega
        simp [hUk0]
    rw [hlow, hhigh]
    by_cases hUk : (U >>> k) % 2 = 1
    · have hUne0 : U ≠ 0 := by intro hc; subst hc; simp at hUk
      simp [hUk, hUne0]; omega
    · have hUk0 : (U >>> k) % 2 = 0 := by omega
      have hU_lt : U < 2 ^ k := by
        have hdiv0 : (U / 2 ^ k) % 2 = 0 := by rw [← Nat.shiftRight_eq_div_pow]; exact hUk0
        have hlt2 : U / 2 ^ k < 2 := Nat.div_lt_of_lt_mul (by rw [Nat.pow_succ] at hU; omega)
        have hq0 : U / 2 ^ k = 0 := by
          generalize U / 2 ^ k = q at hdiv0 hlt2
          omega
        have hdm := Nat.div_add_mod U (2 ^ k)
        have hml := Nat.mod_lt U (Nat.pow_pos (a := 2) (n := k) (by omega))
        rw [hq0, Nat.mul_zero, Nat.zero_add] at hdm
        omega
      simp only [hUk0]
      have h01 : ((0 == 1) = true) = False := by decide
      simp only [h01, ite_false, Int.one_mul]
      rw [ih U hU_lt]
      by_cases h0 : U = 0
      · subst h0
        simp only [beq_self_eq_true, ite_true]
        have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [Nat.pow_succ]; omega
        rw [hpow, Int.natCast_add]
      · simp [h0]
