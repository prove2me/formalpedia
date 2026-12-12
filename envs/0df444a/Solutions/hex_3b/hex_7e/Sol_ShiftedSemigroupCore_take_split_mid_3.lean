-- Prove2me | solution 3 for ShiftedSemigroupCore.take_split_mid
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T08:02:11.748773+00:00
-- url     : https://prove2.me/submissions/7d8350fd-a265-4059-a519-c01a1b8e9656

import Definitions.hex_be.hex_69.Def_ShiftedSemigroupCore_9RP8T2

open ShiftedSemigroupCore

theorem solution (xs : List Nat) (i j : Nat) (hij : i ≤ j) (hjl : j ≤ xs.length) :
    xs.take j = xs.take i ++ (xs.drop i).take (j - i) := by
  have h1 : xs = xs.take i ++ xs.drop i := (List.take_append_drop i xs).symm
  have h2 : (xs.take i ++ xs.drop i).take j =
      (xs.take i).take j ++ (xs.drop i).take (j - (xs.take i).length) := List.take_append
  have hlen_i : (xs.take i).length = i := List.length_take_of_le (by omega)
  have hti : (xs.take i).take j = xs.take i := List.take_of_length_le (by omega)
  rw [hlen_i, hti] at h2
  rw [← h1] at h2
  exact h2
