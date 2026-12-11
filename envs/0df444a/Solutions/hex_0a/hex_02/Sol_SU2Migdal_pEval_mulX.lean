-- Prove2me | solution 1 for SU2Migdal.pEval_mulX
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T14:11:28.3409+00:00
-- url     : https://prove2.me/submissions/2bcad060-19a4-4a5e-939e-037be5a1cf99

import Definitions.hex_01.hex_18.Def_SU2MigdalCrossing_9XCBMN

open SU2Migdal SU2Migdal.GInt SU2Migdal.Mat2 SU2Migdal.IntMat2

theorem solution (p : Poly) (w : Int) :
    pEval (pMulX p) w = w * pEval p w := by
  simp [pMulX, pEval]
