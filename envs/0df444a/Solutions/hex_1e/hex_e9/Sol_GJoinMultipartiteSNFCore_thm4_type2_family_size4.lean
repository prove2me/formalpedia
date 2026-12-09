-- Prove2me | solution 1 for GJoinMultipartiteSNFCore.thm4_type2_family_size4
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T10:00:27.248149+00:00
-- url     : https://prove2.me/submissions/9fc69f56-4d6e-494f-b3e6-4e3e161c8566

import Definitions.hex_ff.hex_db.Def_GJoinMultipartiteSNFCore_89ARFK

open GJoinMultipartiteSNFCore

theorem solution (t : Nat) :
    let q := 1 + 2 * t
    (q - 1 : Int) * 2 - 4 * (t : Int) = 0 := by
  omega
