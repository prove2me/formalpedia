-- Prove2me | solution 1 for YM246.d4_half_integer_reflection_breaks_parity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T08:39:47.02948+00:00
-- url     : https://prove2.me/submissions/4fc4ebcb-901b-4201-bba2-7093eb64e64e

import Definitions.hex_e6.hex_6a.Def_Core_9DATBP

open YM246

theorem solution (x0 x1 x2 x3 m : Int)
    (heven : (x0 + x1 + x2 + x3) % 2 = 0) :
    ((2 * m + 1 - x0) + x1 + x2 + x3) % 2 = 1 := by
  omega
