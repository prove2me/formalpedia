-- Prove2me | solution 1 for ProportionalBipartite.k_mul_propLower_le_eta
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T14:43:17.024005+00:00
-- url     : https://prove2.me/submissions/05477dcc-9107-4f5f-a11e-acabb9d6a775

import Definitions.hex_5c.hex_27.Def_ProportionalBipartiteCore_96180M

open ProportionalBipartite ProportionalBipartite.PinchParams PinchParams

theorem solution (eta k : Nat) :
    k * propLower eta k ≤ eta := by
  unfold propLower
  exact Nat.mul_div_le eta k
