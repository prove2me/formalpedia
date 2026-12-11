-- Prove2me | solution 2 for Width3Beyond3Tenths.countCovering_append
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T09:29:45.55019+00:00
-- url     : https://prove2.me/submissions/2460be56-03f3-414f-b567-da29872f4b1e

import Definitions.hex_fe.hex_04.Def_Width3Beyond3Tenths_8TNSXG

open Width3Beyond3Tenths

theorem solution (x y : Nat) (l1 l2 : List (Nat × Nat × Nat × Nat)) :
    countCovering x y (l1 ++ l2) = countCovering x y l1 + countCovering x y l2 := by
  induction l1 with
  | nil => simp only [List.nil_append, countCovering, Nat.zero_add]
  | cons hd tl ih =>
    cases hd with
    | mk u0 r1 => cases r1 with
      | mk u1 r2 => cases r2 with
        | mk v0 v1 =>
          simp only [List.cons_append, countCovering, ih, Nat.add_assoc]
