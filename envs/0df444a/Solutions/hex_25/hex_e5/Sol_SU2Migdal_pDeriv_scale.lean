-- Prove2me | solution 1 for SU2Migdal.pDeriv_scale
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T14:13:37.937233+00:00
-- url     : https://prove2.me/submissions/ac191f59-71f3-4457-8834-7c18137dca9f

import Definitions.hex_01.hex_18.Def_SU2MigdalCrossing_9XCBMN
import Theorems.hex_57.hex_aa.Thm_SU2Migdal_pDerivAux_scale

open SU2Migdal SU2Migdal.GInt SU2Migdal.Mat2 SU2Migdal.IntMat2

theorem solution (c : Int) (p : Poly) :
    pDeriv (pScale c p) = pScale c (pDeriv p) := by
  cases p with
  | nil => simp [pScale, pDeriv]
  | cons a ps => simp [pScale, pDeriv, pDerivAux_scale]
