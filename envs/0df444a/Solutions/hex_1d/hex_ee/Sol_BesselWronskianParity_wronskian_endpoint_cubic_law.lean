-- Prove2me | solution 1 for BesselWronskianParity.wronskian_endpoint_cubic_law
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T17:00:26.242861+00:00
-- url     : https://prove2.me/submissions/b2699896-8b88-4461-86a3-70614f4b48c3

import Definitions.hex_8e.hex_85.Def_BesselWronskianParity_9X38F6

open BesselWronskianParity

theorem solution (c3 c5 Bpi B3 d : Int) :
    let d2 := d * d
    let d3 := d * d2
    let d4 := d2 * d2
    let d5 := d * d4
    let d7 := d2 * d5
    let FA := c3 * d3 + c5 * d5
    let FB := Bpi * d + B3 * d3
    let dFA := 3 * c3 * d2 + 5 * c5 * d4
    let dFB := Bpi + 3 * B3 * d2
    2 * (FA * dFB - dFA * FB)
    = (-4 * c3 * Bpi) * d3 + (-8 * c5 * Bpi) * d5 + (-4 * c5 * B3) * d7 := by
  dsimp only
  grind
