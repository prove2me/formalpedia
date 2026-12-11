-- Prove2me | solution 2 for ParityEntropyCodeV3.sumRange_flip_bijection
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T14:04:23.378901+00:00
-- url     : https://prove2.me/submissions/37e0edec-5562-43eb-bc47-601da7771933

import Mathlib
import Definitions.hex_11.hex_05.Def_ParityEntropyCodeV3_9WDAA5
open ParityEntropyCodeV3

theorem sumRange_eq (m : Nat) (f : Nat → Int) : sumRange m f = ∑ x ∈ Finset.range m, f x := by
  induction m with
  | zero => simp [sumRange]
  | succ m ih => simp [sumRange, ih, Finset.sum_range_succ]

theorem solution (n i : Nat) (hi : i < n) (f : Nat -> Int) :
    sumRange (2 ^ n) (fun x => f (x ^^^ (1 <<< i))) = sumRange (2 ^ n) f := by
  rw [sumRange_eq, sumRange_eq]
  have h1 : 1 <<< i < 2 ^ n := by
    rw [Nat.shiftLeft_eq, Nat.one_mul]; exact Nat.pow_lt_pow_right (by omega) hi
  refine Finset.sum_nbij' (fun x => x ^^^ (1 <<< i)) (fun x => x ^^^ (1 <<< i)) ?_ ?_ ?_ ?_ ?_
  · intro x hx; simp only [Finset.mem_range] at *; exact Nat.xor_lt_two_pow hx h1
  · intro x hx; simp only [Finset.mem_range] at *; exact Nat.xor_lt_two_pow hx h1
  · intro x _; simp [Nat.xor_assoc]
  · intro x _; simp [Nat.xor_assoc]
  · intro x _; rfl
