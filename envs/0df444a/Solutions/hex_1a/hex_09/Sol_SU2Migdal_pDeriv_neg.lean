-- Prove2me | solution 1 for SU2Migdal.pDeriv_neg
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T14:12:47.553217+00:00
-- url     : https://prove2.me/submissions/705bb481-c8c7-4ead-b0e6-44a26d85ea58

import Definitions.hex_01.hex_18.Def_SU2MigdalCrossing_9XCBMN
import Theorems.hex_89.hex_9e.Thm_SU2Migdal_pDerivAux_neg

open SU2Migdal SU2Migdal.GInt SU2Migdal.Mat2 SU2Migdal.IntMat2

theorem solution (p : Poly) :
    pDeriv (pNeg p) = pNeg (pDeriv p) := by
  cases p with
  | nil => simp [pNeg, pDeriv]
  | cons a ps => simp [pNeg, pDeriv, pDerivAux_neg]
