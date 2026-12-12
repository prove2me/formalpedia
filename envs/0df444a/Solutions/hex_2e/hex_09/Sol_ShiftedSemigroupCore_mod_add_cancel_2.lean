-- Prove2me | solution 2 for ShiftedSemigroupCore.mod_add_cancel
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T07:34:28.877546+00:00
-- url     : https://prove2.me/submissions/f3ef642f-763d-4567-9fc8-e6b0f3a3fa58

import Mathlib

theorem solution {a b c : Nat} (hc : 0 < c) (h : (a + b) % c = a % c) : b % c = 0 := by
  have := Nat.add_mod a b c
  have h2 : (a % c + b % c) % c = a % c := by rw [← this]; exact h
  have h3 := Nat.mod_lt a hc
  have h4 := Nat.mod_lt b hc
  rcases Nat.lt_or_ge (a % c + b % c) c with h5 | h5
  · rw [Nat.mod_eq_of_lt h5] at h2; omega
  · rw [Nat.mod_eq_sub_mod h5, Nat.mod_eq_of_lt (by omega)] at h2; omega
