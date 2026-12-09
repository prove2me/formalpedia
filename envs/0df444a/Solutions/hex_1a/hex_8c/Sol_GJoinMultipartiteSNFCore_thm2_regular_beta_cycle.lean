-- Prove2me | solution 1 for GJoinMultipartiteSNFCore.thm2_regular_beta_cycle
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T09:58:53.112205+00:00
-- url     : https://prove2.me/submissions/0435a8b4-8696-4c0c-a21e-992a610f7087

import Definitions.hex_ff.hex_db.Def_GJoinMultipartiteSNFCore_89ARFK

open GJoinMultipartiteSNFCore

theorem solution (m : Nat) (hm : 3 <= m) :
    betaReg m 2 = 2 * (m - 2) := by
  unfold betaReg
  omega
