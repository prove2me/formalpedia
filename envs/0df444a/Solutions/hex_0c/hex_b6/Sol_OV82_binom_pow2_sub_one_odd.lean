-- Prove2me | solution 1 for OV82.binom_pow2_sub_one_odd
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T05:43:34.306307+00:00
-- url     : https://prove2.me/submissions/2af9a6ff-b351-4a0d-b490-8dd4be25047a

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

theorem solution (a : Nat) :
    ∀ k, k ≤ 2 ^ a - 1 → binom (2 ^ a - 1) k % 2 = 1 := by
  have hpos : 0 < 2 ^ a := by positivity
  intro k
  induction k with
  | zero => intro _; simp [binom]
  | succ k ih =>
    intro hk
    have h1 := ih (by omega)
    rw [binom_eq_choose] at h1 ⊢
    have h2 := Nat.Prime.dvd_choose_pow Nat.prime_two (by omega : k + 1 ≠ 0) (by omega : k + 1 ≠ 2 ^ a)
    have e : (2 ^ a - 1 + 1).choose (k+1) = (2^a-1).choose k + (2^a-1).choose (k+1) := Nat.choose_succ_succ _ _
    have e2 : 2 ^ a - 1 + 1 = 2 ^ a := by omega
    rw [e2] at e
    omega
