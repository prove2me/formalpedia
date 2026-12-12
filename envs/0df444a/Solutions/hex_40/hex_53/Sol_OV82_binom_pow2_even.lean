-- Prove2me | solution 1 for OV82.binom_pow2_even
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T05:42:54.498553+00:00
-- url     : https://prove2.me/submissions/5a139065-e107-466b-b99a-94673e316d99

import Mathlib.Algebra.Ring.Parity
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Data.Nat.Choose.Lucas
import Definitions.hex_85.hex_0f.Def_OV82_VonZurGathenRoche_8GE8WM

open OV82


theorem binom_eq_choose (n k : Nat) : binom n k = n.choose k := by
  induction n generalizing k with
  | zero => cases k <;> simp [binom]
  | succ n ih => cases k with
    | zero => simp [binom]
    | succ k => rw [binom, ih, ih, Nat.choose_succ_succ]

theorem solution (a k : Nat) (hk1 : 1 ≤ k) (hk2 : k < 2 ^ a) :
    binom (2 ^ a) k % 2 = 0 := by
  rw [binom_eq_choose]
  have := Nat.Prime.dvd_choose_pow Nat.prime_two (by omega : k ≠ 0) (by omega : k ≠ 2 ^ a)
  omega
