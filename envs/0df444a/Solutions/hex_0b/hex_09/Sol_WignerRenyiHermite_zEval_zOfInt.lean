-- Prove2me | solution 1 for WignerRenyiHermite.zEval_zOfInt
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T23:24:53.177075+00:00
-- url     : https://prove2.me/submissions/700a8a06-3d17-47e9-931b-a3df7e867f89

import Definitions.hex_d1.hex_e2.Def_WignerRenyiHermiteHouseholder_8NBVZC

open WignerRenyiHermite WignerRenyiHermite.PExpr

theorem solution (c : Int) : zEval (zOfInt c) = c := by
  cases c with
  | ofNat n => simp [zEval, zOfInt]
  | negSucc n => simp [zEval, zOfInt]; omega
