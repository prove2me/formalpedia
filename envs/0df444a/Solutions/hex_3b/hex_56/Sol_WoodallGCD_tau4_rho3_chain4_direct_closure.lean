-- Prove2me | solution 1 for WoodallGCD.tau4_rho3_chain4_direct_closure
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T01:48:02.858242+00:00
-- url     : https://prove2.me/submissions/09e4a1c9-6034-4897-b9c3-2046f26788d8

import Definitions.hex_79.hex_35.Def_WoodallGCDChainClosure_87PTWT

open WoodallGCD

theorem solution (d0 d1 d2 d3 : Int) (hsum : d0 + d1 + d2 + d3 = 3) :
    (1 - d2 - 2 * d1 ≥ 0) ∨ (1 - d3 - 2 * d2 ≥ 0) ∨
    (1 - d0 - 2 * d3 ≥ 0) ∨ (1 - d1 - 2 * d0 ≥ 0) := by
  rcases Classical.em (d1 < 1) with h1 | h1 <;> rcases Classical.em (d2 < 1) with h2 | h2 <;>
  rcases Classical.em (d3 < 1) with h3 | h3 <;> rcases Classical.em (d0 < 1) with h0 | h0 <;> omega
