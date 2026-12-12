-- Prove2me | solution 1 for ShiftedSemigroupCore.take_split_mid
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T07:16:38.943086+00:00
-- url     : https://prove2.me/submissions/f1b43745-8a18-4098-9a28-5e9ac69d93ad

import Mathlib
import Definitions.hex_be.hex_69.Def_ShiftedSemigroupCore_9RP8T2

open ShiftedSemigroupCore

theorem solution (xs : List Nat) (i j : Nat) (hij : i ≤ j) (hjl : j ≤ xs.length) :
    xs.take j = xs.take i ++ (xs.drop i).take (j - i) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hij
  rw [List.take_add]
  simp
