-- Prove2me | solution 1 for BesselWronskianParity.global_ratio_gap_exact_decomp
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T17:01:30.584409+00:00
-- url     : https://prove2.me/submissions/16e2ba4b-23b0-4116-9c76-6e6f26242594

import Definitions.hex_8e.hex_85.Def_BesselWronskianParity_9X38F6

open BesselWronskianParity

theorem solution (m beta R : Int) :
    let P := beta * beta * (1 - R * R * R * R)
             - 2 * beta * ((m + 2) * R + (m - 1) * R * R * R)
             + 4 * (2 * m + 1) * R * R
    let d_num := beta * (1 - R * R) - (2 * m + 1) * R
    P = d_num * (beta * (1 + R * R) - 3 * R) + (2 * m + 1) * R * R := by
  dsimp only
  grind
