-- Prove2me | solution 2 for SubtractionSolitonCore.evalPoly_scale
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T00:55:32.099975+00:00
-- url     : https://prove2.me/submissions/20a48d24-0985-47c3-b91c-ae0e86280b12

import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Cases
import Mathlib.Tactic.Push
import Definitions.hex_af.hex_8a.Def_SubtractionSolitonCore_9KNB78

open SubtractionSolitonCore

theorem solution (c : Int) (as : List Int) (t : Int) :
    evalPoly (polyScale c as) t = c * evalPoly as t := by
  induction as with
  | nil => simp [polyScale, evalPoly]
  | cons a as ih => simp only [polyScale, evalPoly, ih]; ring
