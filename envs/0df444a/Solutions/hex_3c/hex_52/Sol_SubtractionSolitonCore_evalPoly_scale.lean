-- Prove2me | solution 1 for SubtractionSolitonCore.evalPoly_scale
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T00:55:22.179231+00:00
-- url     : https://prove2.me/submissions/a3f8f1e9-805d-4f4c-ad3c-439d281e5d0a

import Definitions.hex_af.hex_8a.Def_SubtractionSolitonCore_9KNB78

open SubtractionSolitonCore

theorem solution (c : Int) (as : List Int) (t : Int) :
    evalPoly (polyScale c as) t = c * evalPoly as t := by
  induction as with
  | nil => simp [polyScale, evalPoly]
  | cons a as ih =>
    simp only [polyScale, evalPoly, ih, Int.mul_add]
    rw [Int.mul_left_comm c t (evalPoly as t)]
