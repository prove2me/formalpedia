-- Prove2me | solution 1 for Width3Beyond3Tenths.countCovering_append
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T09:28:45.987304+00:00
-- url     : https://prove2.me/submissions/5e08739d-4610-4b69-af08-910b00910b09

import Definitions.hex_fe.hex_04.Def_Width3Beyond3Tenths_8TNSXG
import Mathlib.Tactic

open Width3Beyond3Tenths
theorem solution (x y : Nat) (l1 l2 : List (Nat × Nat × Nat × Nat)) :
    countCovering x y (l1 ++ l2) = countCovering x y l1 + countCovering x y l2 := by
  induction l1 with
  | nil => simp [countCovering]
  | cons h t ih =>
    obtain ⟨a, b, c, d⟩ := h
    simp only [List.cons_append, countCovering, ih]
    omega
