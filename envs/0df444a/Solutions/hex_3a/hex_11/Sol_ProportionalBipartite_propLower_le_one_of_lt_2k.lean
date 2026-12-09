-- Prove2me | solution 1 for ProportionalBipartite.propLower_le_one_of_lt_2k
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T14:41:35.993022+00:00
-- url     : https://prove2.me/submissions/1233a206-d65b-45a3-bbb1-f2ef548a4040

import Definitions.hex_5c.hex_27.Def_ProportionalBipartiteCore_96180M
import Theorems.hex_78.hex_63.Thm_ProportionalBipartite_div_lt_of_lt_mul_constructive

open ProportionalBipartite ProportionalBipartite.PinchParams PinchParams

theorem solution {eta k : Nat} (h : eta < 2 * k) :
    propLower eta k ≤ 1 := by
  unfold propLower
  have h1 : eta < k * 2 := by omega
  have h2 : eta / k < 2 := div_lt_of_lt_mul_constructive h1
  omega
