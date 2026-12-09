-- Prove2me | solution 1 for WoodallTropicalFarkas.three_corner_chain_closure
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T19:50:58.859036+00:00
-- url     : https://prove2.me/submissions/afd55dc8-3242-40d7-b41f-9022e9344fc1

import Definitions.hex_f6.hex_9b.Def_WoodallTropicalFarkas_801TVZ

open WoodallTropicalFarkas

theorem solution (phi md1 md2 md3 slack rho : Int)
    (hid : 3 * phi = md1 + md2 + md3 - rho + slack)
    (h1 : md1 >= 1) (h2 : md2 >= 1) (h3 : md3 >= 1) (hsl : slack >= 0) :
    (rho <= 5 -> phi >= 0) /\ (rho <= 2 -> phi >= 1) := by
  constructor <;> intro hr <;> omega
