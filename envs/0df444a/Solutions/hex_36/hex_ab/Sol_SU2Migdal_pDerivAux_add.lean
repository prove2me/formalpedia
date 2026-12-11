-- Prove2me | solution 1 for SU2Migdal.pDerivAux_add
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T14:11:40.084333+00:00
-- url     : https://prove2.me/submissions/63cbb6bc-9f67-4849-bcc3-824a15736dc2

import Definitions.hex_01.hex_18.Def_SU2MigdalCrossing_9XCBMN

open SU2Migdal SU2Migdal.GInt SU2Migdal.Mat2 SU2Migdal.IntMat2

theorem solution (k : Int) (p q : Poly) :
    pDerivAux k (pAdd p q) = pAdd (pDerivAux k p) (pDerivAux k q) := by
  induction p generalizing q k with
  | nil => simp [pAdd, pDerivAux]
  | cons a ps ih =>
    cases q with
    | nil => simp [pAdd, pDerivAux]
    | cons b qs => simp [pAdd, pDerivAux, Int.mul_add, ih]
