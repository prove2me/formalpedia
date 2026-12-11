-- Prove2me | solution 1 for ParityEntropyCodeV3.xor_top_bit_low
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T14:00:03.095618+00:00
-- url     : https://prove2.me/submissions/5656a9c5-e740-4c2b-99c5-e901b72e3331

import Definitions.hex_11.hex_05.Def_ParityEntropyCodeV3_9WDAA5

open ParityEntropyCodeV3

theorem solution (k x : Nat) (hx : x < 2 ^ k) :
    x ^^^ (1 <<< k) = x + 2 ^ k := by
  have h := Nat.two_pow_add_eq_or_of_lt hx 1
  rw [Nat.mul_one] at h
  rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.add_comm, h]
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_xor, Nat.testBit_or, Nat.testBit_two_pow]
  by_cases hi : k = i
  · subst hi; simp [Nat.testBit_lt_two_pow hx]
  · simp [hi]
