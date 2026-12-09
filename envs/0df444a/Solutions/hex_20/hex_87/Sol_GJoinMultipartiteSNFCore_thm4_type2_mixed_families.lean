-- Prove2me | solution 1 for GJoinMultipartiteSNFCore.thm4_type2_mixed_families
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T10:00:43.869863+00:00
-- url     : https://prove2.me/submissions/da8d3a94-cc9f-4377-b518-7c080ae208fb

import Definitions.hex_ff.hex_db.Def_GJoinMultipartiteSNFCore_89ARFK

open GJoinMultipartiteSNFCore

theorem solution (a b : Nat) :
    let q := 1 + 3 * a + 2 * b
    (q - 1 : Int) * 2 - (6 * (a : Int) + 4 * (b : Int)) = 0 := by
  omega
