-- Prove2me | solution 1 for QuditBH.sumDiffSq_eq
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-12T14:58:18.980129+00:00
-- url     : https://prove2.me/submissions/d87b85b6-6ee1-42b1-ac7c-f82c1c557206

import Definitions.hex_ff.hex_42.Def_QuditBH_8X0BP3

open QuditBH
theorem solution (x : Int) : ∀ (xs : List Int),
    sumDiffSq x xs = (xs.length : Int) * (x * x) - 2 * (x * listSum xs) + listSumSq xs := by
  intro xs
  induction xs with
  | nil => simp [sumDiffSq, listSum, listSumSq]
  | cons y ys ih =>
    simp only [sumDiffSq, listSum, listSumSq, List.length_cons, ih]
    grind
