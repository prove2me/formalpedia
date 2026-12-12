-- Prove2me | solution 2 for Airr_9WBRNC.Width3GlobalEightTwentyFifths.thm57_c1_a1_annihilator_sum
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T21:22:52.535899+00:00
-- url     : https://prove2.me/submissions/5acf36da-05a2-48eb-a6f8-d3bbd77a9fd8

import Definitions.hex_13.hex_25.Def_Width3GlobalEightTwentyFifths_9WBRNC

open Airr_9WBRNC.Width3GlobalEightTwentyFifths Airr_9WBRNC.Width3GlobalEightTwentyFifths.Q Airr_9WBRNC Width3GlobalEightTwentyFifths Q

theorem solution (c zA zB mu t : Int)
    (hsum : zA + zB = mu - t) :
    c * zA + c * zB = c * (mu - t) := by
  rw [← Int.mul_add, hsum]
