-- Prove2me | solution 1 for GJoinMultipartiteSNFCore.thm3_apex_odd_when_n_even
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T09:59:26.246405+00:00
-- url     : https://prove2.me/submissions/2b6eae45-0898-4550-a975-339f9ece6734

import Definitions.hex_ff.hex_db.Def_GJoinMultipartiteSNFCore_89ARFK

open GJoinMultipartiteSNFCore

theorem solution (k r : Nat) :
    ((2 * k : Int) - 1 - 2 * (r : Int)) = 2 * ((k : Int) - (r : Int) - 1) + 1 := by
  omega
