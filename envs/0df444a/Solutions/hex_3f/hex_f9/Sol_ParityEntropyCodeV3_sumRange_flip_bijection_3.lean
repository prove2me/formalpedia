-- Prove2me | solution 3 for ParityEntropyCodeV3.sumRange_flip_bijection
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T22:42:18.983536+00:00
-- url     : https://prove2.me/submissions/44be6024-e771-4d11-b7c6-74876bf4c533

import Definitions.hex_11.hex_05.Def_ParityEntropyCodeV3_9WDAA5
import Theorems.hex_92.hex_5d.Thm_ParityEntropyCodeV3_sumRange_congr
import Theorems.hex_5f.hex_04.Thm_ParityEntropyCodeV3_sumRange_split_pow2
import Theorems.hex_ed.hex_0d.Thm_ParityEntropyCodeV3_xor_add_pow2_low
import Theorems.hex_7c.hex_ef.Thm_ParityEntropyCodeV3_xor_top_bit_high
import Theorems.hex_15.hex_b4.Thm_ParityEntropyCodeV3_xor_top_bit_low

open ParityEntropyCodeV3

theorem solution (n i : Nat) (hi : i < n) (f : Nat -> Int) :
    sumRange (2 ^ n) (fun x => f (x ^^^ (1 <<< i))) = sumRange (2 ^ n) f := by
  induction n generalizing f with
  | zero => omega
  | succ k ih =>
    rw [sumRange_split_pow2, sumRange_split_pow2]
    by_cases heq : i = k
    · subst heq
      have h1 : sumRange (2 ^ i) (fun x => f (x ^^^ (1 <<< i))) =
          sumRange (2 ^ i) (fun x => f (x + 2 ^ i)) := by
        apply sumRange_congr; intro x hx; rw [xor_top_bit_low i x hx]
      have h2 : sumRange (2 ^ i) (fun x => f ((x + 2 ^ i) ^^^ (1 <<< i))) =
          sumRange (2 ^ i) f := by
        apply sumRange_congr; intro x hx; rw [xor_top_bit_high i x hx]
      rw [h1, h2]; omega
    · have hik : i < k := by omega
      have h1 := ih hik f
      have h2 : sumRange (2 ^ k) (fun x => f ((x + 2 ^ k) ^^^ (1 <<< i))) =
          sumRange (2 ^ k) (fun x => f (x + 2 ^ k)) := by
        have hcongr : sumRange (2 ^ k) (fun x => f ((x + 2 ^ k) ^^^ (1 <<< i))) =
            sumRange (2 ^ k) (fun x => f ((x ^^^ (1 <<< i)) + 2 ^ k)) := by
          apply sumRange_congr; intro x hx; rw [xor_add_pow2_low k i x hik hx]
        rw [hcongr]
        exact ih hik (fun x => f (x + 2 ^ k))
      rw [h1, h2]
