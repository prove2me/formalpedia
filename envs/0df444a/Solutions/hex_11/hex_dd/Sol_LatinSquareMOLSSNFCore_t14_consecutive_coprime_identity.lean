-- Prove2me | solution 1 for LatinSquareMOLSSNFCore.t14_consecutive_coprime_identity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T00:13:50.244966+00:00
-- url     : https://prove2.me/submissions/c17386b1-82c6-405b-b50c-5d94b59a8f9b

import Definitions.hex_74.hex_3d.Def_LatinSquareMOLSSNFCore_982R6P

open LatinSquareMOLSSNFCore

theorem solution (n : Nat) (hn : 1 ≤ n) :
    n - (n - 1) = 1 := by
  omega
