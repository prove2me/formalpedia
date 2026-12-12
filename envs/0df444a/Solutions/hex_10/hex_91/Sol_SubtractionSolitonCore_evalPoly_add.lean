-- Prove2me | solution 1 for SubtractionSolitonCore.evalPoly_add
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T00:55:10.946118+00:00
-- url     : https://prove2.me/submissions/e6d7c831-ad38-4b2c-8e47-964582e79e11

import Definitions.hex_af.hex_8a.Def_SubtractionSolitonCore_9KNB78

open SubtractionSolitonCore

theorem solution (as bs : List Int) (t : Int) :
    evalPoly (polyAdd as bs) t = evalPoly as t + evalPoly bs t := by
  induction as generalizing bs with
  | nil => simp [polyAdd, evalPoly]
  | cons a as ih =>
    cases bs with
    | nil => simp [polyAdd, evalPoly]
    | cons b bs =>
      simp only [polyAdd, evalPoly, ih bs, Int.mul_add]
      omega
