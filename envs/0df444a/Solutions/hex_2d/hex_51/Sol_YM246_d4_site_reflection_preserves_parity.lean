-- Prove2me | solution 1 for YM246.d4_site_reflection_preserves_parity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T08:40:03.618425+00:00
-- url     : https://prove2.me/submissions/9ee330bd-fea8-4597-82b1-3d807dd9c636

import Definitions.hex_e6.hex_6a.Def_Core_9DATBP

open YM246

theorem solution (x0 x1 x2 x3 m : Int)
    (heven : (x0 + x1 + x2 + x3) % 2 = 0) :
    ((2 * m - x0) + x1 + x2 + x3) % 2 = 0 := by
  omega
