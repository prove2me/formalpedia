-- Prove2me | solution 1 for AllRLorentzKKTHamming.common_neighbor_all_r_contraction
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T20:44:25.681955+00:00
-- url     : https://prove2.me/submissions/138e0add-1f8a-4eac-b13b-8b6535a3c5b4

import Definitions.hex_e7.hex_09.Def_AllRLorentzKKTHamming_89GTTT

open AllRLorentzKKTHamming

theorem solution (num den : Int) (_hden : 0 < den) (hlt : num < den) :
    2 * den < 3 * den - num := by
  omega
