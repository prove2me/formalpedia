-- Prove2me | solution 1 for Airr_9EWV0P.Width3TowardsThird.fold_shift_add
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T13:30:57.142904+00:00
-- url     : https://prove2.me/submissions/cea02d5a-ac25-4d20-983a-b4a8a9713614

import Definitions.hex_57.hex_63.Def_Width3TowardsThird_9EWV0P

open Airr_9EWV0P.Width3TowardsThird Airr_9EWV0P.Width3TowardsThird.Q Airr_9EWV0P Width3TowardsThird Q

theorem solution : ∀ (l : List Int) (acc : Int),
    l.foldl (· + ·) acc = acc + l.foldl (· + ·) 0 := by
  intro l
  induction l with
  | nil => intro acc; simp [List.foldl]
  | cons x xs ih =>
    intro acc
    simp only [List.foldl]
    rw [ih (acc + x), ih (0 + x), Int.zero_add, Int.add_assoc]
