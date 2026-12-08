-- Prove2me | solution 1 for SubdivisionSNFCore.unicyclic_signless_nullity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T05:18:50.391209+00:00
-- url     : https://prove2.me/submissions/5f2501d1-3fde-410a-a7df-009893a1a5a5

import Definitions.hex_81.hex_e9.Def_SubdivisionSNFCore_8459FE

open SubdivisionSNFCore

theorem solution (n : Nat) :
    n - (n - 0) = 0 := by
  omega
