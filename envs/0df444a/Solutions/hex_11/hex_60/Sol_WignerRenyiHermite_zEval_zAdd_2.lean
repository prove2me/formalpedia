-- Prove2me | solution 2 for WignerRenyiHermite.zEval_zAdd
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T23:23:45.627053+00:00
-- url     : https://prove2.me/submissions/225ce519-689e-4393-bddc-bd5f4ed4a4be

import Definitions.hex_d1.hex_e2.Def_WignerRenyiHermiteHouseholder_8NBVZC

open WignerRenyiHermite WignerRenyiHermite.PExpr

theorem solution (a b : ZPair) : zEval (zAdd a b) = zEval a + zEval b := by
  simp [zEval, zAdd]; omega
