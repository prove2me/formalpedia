-- Prove2me | solution 1 for OddDoubledOddSNFCore.t14_doubled_o3_snf_rank
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T01:22:44.354473+00:00
-- url     : https://prove2.me/submissions/a67f106e-ebf5-4d1c-ac2d-f84e00ab9d79

import Definitions.hex_ad.hex_16.Def_OddDoubledOddSNFCore_8KM9CJ

open OddDoubledOddSNFCore

theorem solution :
    2 + 3 + 1 + 14 = doubledVertexCount 3 ∧
    14 + 1 + 1 + 2 + 1 + 1 = doubledVertexCount 3 := by decide
