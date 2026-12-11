-- Prove2me | solution 1 for SU2Migdal.pEval_scale
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T14:11:11.395539+00:00
-- url     : https://prove2.me/submissions/9eae52ea-2a39-4148-9521-2eede2705c24

import Definitions.hex_01.hex_18.Def_SU2MigdalCrossing_9XCBMN

open SU2Migdal SU2Migdal.GInt SU2Migdal.Mat2 SU2Migdal.IntMat2

theorem solution (c : Int) (p : Poly) (w : Int) :
    pEval (pScale c p) w = c * pEval p w := by
  induction p with
  | nil => simp [pScale, pEval]
  | cons a ps ih => simp only [pScale, pEval, ih]; grind
