-- Prove2me | solution 2 for SubtractionSolitonCore.evalPoly_add
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T00:55:15.024012+00:00
-- url     : https://prove2.me/submissions/7fca2026-b0f8-4da5-8fe5-9a6ca7f6b1eb

import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Cases
import Mathlib.Tactic.Push
import Definitions.hex_af.hex_8a.Def_SubtractionSolitonCore_9KNB78

open SubtractionSolitonCore

theorem solution (as bs : List Int) (t : Int) :
    evalPoly (polyAdd as bs) t = evalPoly as t + evalPoly bs t := by
  induction as generalizing bs with
  | nil => simp [polyAdd, evalPoly]
  | cons a as ih =>
    cases bs with
    | nil => simp [polyAdd, evalPoly]
    | cons b bs => simp only [polyAdd, evalPoly, ih]; ring
