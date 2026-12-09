-- Prove2me | solution 1 for GJoinMultipartiteSNFCore.thm4_type2_family_size3
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T10:00:10.631117+00:00
-- url     : https://prove2.me/submissions/a558559b-8e3d-49b6-b6b9-e0d474157094

import Definitions.hex_ff.hex_db.Def_GJoinMultipartiteSNFCore_89ARFK

open GJoinMultipartiteSNFCore

theorem solution (t : Nat) :
    let q := 1 + 3 * t
    (q - 1 : Int) - 3 * (t : Int) = 0 := by
  omega
