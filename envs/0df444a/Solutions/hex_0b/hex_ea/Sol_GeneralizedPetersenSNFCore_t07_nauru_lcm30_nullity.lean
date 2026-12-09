-- Prove2me | solution 1 for GeneralizedPetersenSNFCore.t07_nauru_lcm30_nullity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T14:02:39.883937+00:00
-- url     : https://prove2.me/submissions/61d4d4a1-2181-4b84-859f-ce831e726090

import Definitions.hex_b5.hex_5b.Def_GeneralizedPetersenSNFCore_9CGTVN

open GeneralizedPetersenSNFCore

theorem solution :
    nullityGP2A 30 = 6 ∧ gp2RankA 30 = 54 := by
  decide
