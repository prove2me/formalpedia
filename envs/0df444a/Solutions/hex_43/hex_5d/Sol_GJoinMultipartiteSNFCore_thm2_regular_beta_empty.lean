-- Prove2me | solution 1 for GJoinMultipartiteSNFCore.thm2_regular_beta_empty
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T09:58:36.56067+00:00
-- url     : https://prove2.me/submissions/7cc9eec8-8a61-48a9-b6f9-8bf26a8d0331

import Definitions.hex_ff.hex_db.Def_GJoinMultipartiteSNFCore_89ARFK

open GJoinMultipartiteSNFCore

theorem solution (m : Nat) (hm : 1 <= m) :
    betaReg m 0 = 2 * (m - 1) := by
  unfold betaReg
  omega
