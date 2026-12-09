-- Prove2me | solution 1 for WoodallTropicalFarkas.three_corner_star_exact_zero_slack
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T19:51:15.724957+00:00
-- url     : https://prove2.me/submissions/58237c95-bd59-4325-b556-1783b751b38a

import Definitions.hex_f6.hex_9b.Def_WoodallTropicalFarkas_801TVZ

open WoodallTropicalFarkas

theorem solution
    (m10 m12 m20 m21 f0_0 f0_1 f0_2 f1_0 f1_1 f1_2 b0 b1 b2 b3 : Int)
    (hf0 : f0_0 + f0_1 + f0_2 = b0 + b1 + b2 + b3)
    (hf1 : f1_0 + f1_1 + f1_2 = b0 + b1 + b2 + b3) :
    (m10 + m12 + m20 + m21) + b1 + b2 + 2 * b3 - f0_1 - f1_2 =
    (f0_0 + f0_2 - (b0 + b2) + m10 + m12) + (f1_0 + f1_1 - (b0 + b1) + m20 + m21) := by
  omega
