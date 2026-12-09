-- Prove2me | solution 1 for WoodallTropicalFarkas.two_corner_exact_identity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T19:51:44.439827+00:00
-- url     : https://prove2.me/submissions/156f1f51-c6d3-48e1-86c4-5bdce4427904

import Definitions.hex_f6.hex_9b.Def_WoodallTropicalFarkas_801TVZ

open WoodallTropicalFarkas

theorem solution
    (m10 m12 f0_0 f0_1 b0 b1 b2 b3 : Int)
    (hf0 : f0_0 + f0_1 = b0 + b1 + b2 + b3) :
    (m10 + m12) + b1 + b2 + 2 * b3 - f0_1 = (f0_0 - b0 + m10) + m12 + b3 := by
  omega
