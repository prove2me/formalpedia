-- Prove2me | solution 1 for SU2Migdal.pEval_deriv_mulX
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T14:14:11.729192+00:00
-- url     : https://prove2.me/submissions/0648fd24-fd40-41ed-97ae-b1d54aae516f

import Definitions.hex_01.hex_18.Def_SU2MigdalCrossing_9XCBMN
import Theorems.hex_8a.hex_69.Thm_SU2Migdal_pDerivAux_shift
import Theorems.hex_63.hex_d1.Thm_SU2Migdal_pEval_add

open SU2Migdal SU2Migdal.GInt SU2Migdal.Mat2 SU2Migdal.IntMat2

theorem solution (p : Poly) (w : Int) :
    pEval (pDeriv (pMulX p)) w = pEval p w + w * pEval (pDeriv p) w := by
  cases p with
  | nil => simp [pMulX, pDeriv, pDerivAux, pEval]
  | cons a ps =>
    simp only [pMulX, pDeriv, pDerivAux, pEval, Int.one_mul]
    rw [pDerivAux_shift 1 ps, pEval_add]
    grind
