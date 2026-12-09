-- Prove2me | solution 1 for CoronaSNFCore.adj_clique_corona_poly
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T11:05:55.626925+00:00
-- url     : https://prove2.me/submissions/95016e05-5ffb-43e5-ab60-e4c21e9e6d45

import Definitions.hex_b0.hex_6c.Def_CoronaSNFCore_8H68FT

open CoronaSNFCore

theorem solution (m k : Int) :
    k - ((-1) + k * 1) * m = k - (k - 1) * m := by
  rw [Int.mul_one]
  have : (-1 : Int) + k = k - 1 := by omega
  rw [this]
