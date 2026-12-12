-- Prove2me | solution 1 for ShiftedSemigroupCore.mod_add_cancel
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T07:16:37.371793+00:00
-- url     : https://prove2.me/submissions/699ed2c7-6808-4fb8-9de5-73d577053ffd

import Mathlib
import Definitions.hex_be.hex_69.Def_ShiftedSemigroupCore_9RP8T2

open ShiftedSemigroupCore

theorem solution {a b c : Nat} (hc : 0 < c) (h : (a + b) % c = a % c) :
    b % c = 0 := by
  have h2 : (a + b) % c = (a + 0) % c := by simpa using h
  have := Nat.ModEq.add_left_cancel' a h2
  simpa [Nat.ModEq] using this
