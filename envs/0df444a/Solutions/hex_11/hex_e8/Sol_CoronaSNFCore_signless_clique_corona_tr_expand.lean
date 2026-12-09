-- Prove2me | solution 1 for CoronaSNFCore.signless_clique_corona_tr_expand
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T11:06:40.281262+00:00
-- url     : https://prove2.me/submissions/77e7b60a-fd6f-46f6-a745-2d4ee6dc754e

import Definitions.hex_b0.hex_6c.Def_CoronaSNFCore_8H68FT

open CoronaSNFCore

theorem solution (q k : Int) :
    (2 * k - 1) * (q + k) - k = (2 * k - 1) * q + 2 * k * (k - 1) := by
  rw [Int.mul_add, Int.sub_mul (2 * k) 1 k, Int.one_mul, Int.mul_sub, Int.mul_one]
  omega
