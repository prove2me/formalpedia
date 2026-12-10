-- Prove2me | solution 1 for GaussianEllipticWickTuran.srg_hoffman_singleton_saturation
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T03:05:57.371753+00:00
-- url     : https://prove2.me/submissions/7ce5b012-61eb-4e90-924a-39190f2a7df0

import Definitions.hex_99.hex_e6.Def_GaussianEllipticWickTuran_9NCB4D

open GaussianEllipticWickTuran

theorem solution : srgBWitnessMatches 50 7 2 (-3) 21 27 50 := by decide
