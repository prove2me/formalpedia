-- Prove2me | solution 1 for GaussianEllipticWickTuran.srg_m22_saturation
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T03:06:25.485308+00:00
-- url     : https://prove2.me/submissions/c61d15ea-8296-4ad7-822a-0fc9edfc2ad5

import Definitions.hex_99.hex_e6.Def_GaussianEllipticWickTuran_9NCB4D

open GaussianEllipticWickTuran

theorem solution : srgBWitnessMatches 77 16 2 (-6) 21 27 44 := by decide
