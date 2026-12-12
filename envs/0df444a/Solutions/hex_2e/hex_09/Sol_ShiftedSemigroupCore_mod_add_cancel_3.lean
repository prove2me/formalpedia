-- Prove2me | solution 3 for ShiftedSemigroupCore.mod_add_cancel
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T07:39:16.337476+00:00
-- url     : https://prove2.me/submissions/c7569198-8c52-4321-85de-53f3f7c21874

import Mathlib
import Definitions.hex_be.hex_69.Def_ShiftedSemigroupCore_9RP8T2

open ShiftedSemigroupCore
theorem solution {a b c : Nat} (hc : 0 < c) (h : (a + b) % c = a % c) :
    b % c = 0 := by
  have h1 := Nat.add_mod a b c
  have h2 := Nat.mod_lt a hc
  have h3 := Nat.mod_lt b hc
  by_cases hl : a % c + b % c < c
  · rw [Nat.mod_eq_of_lt hl] at h1; omega
  · have hge : c ≤ a % c + b % c := by omega
    have e1 := Nat.mod_eq_sub_mod hge
    have e2 : (a % c + b % c - c) % c = a % c + b % c - c := Nat.mod_eq_of_lt (by omega)
    omega
