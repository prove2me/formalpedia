-- Prove2me | solution 2 for Airr_9WBRNC.Width3GlobalEightTwentyFifths.thm51_grothendieck_coords_exact
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T21:21:23.876474+00:00
-- url     : https://prove2.me/submissions/dbcc659b-fdcf-47e3-8852-341f66d96958

import Definitions.hex_13.hex_25.Def_Width3GlobalEightTwentyFifths_9WBRNC

open Airr_9WBRNC.Width3GlobalEightTwentyFifths Airr_9WBRNC.Width3GlobalEightTwentyFifths.Q Airr_9WBRNC Width3GlobalEightTwentyFifths Q

theorem solution (rt lA lB D mu : Int)
    (hsum : rt + lA + lB = D) :
    rt * mu + lA * mu + lB * mu = D * mu ∧
    (lA * mu) * (lB * mu) = (lA * lB) * (mu * mu) := by
  constructor
  · rw [← Int.add_mul, ← Int.add_mul, hsum]
  · rw [Int.mul_assoc, Int.mul_left_comm mu lB mu, ← Int.mul_assoc, ← Int.mul_assoc]
