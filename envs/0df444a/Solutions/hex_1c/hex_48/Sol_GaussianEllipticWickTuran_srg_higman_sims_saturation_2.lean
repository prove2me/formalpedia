-- Prove2me | solution 2 for GaussianEllipticWickTuran.srg_higman_sims_saturation
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T03:06:36.982539+00:00
-- url     : https://prove2.me/submissions/4c771683-394b-46a4-b0c7-c656eefb21aa

import Definitions.hex_99.hex_e6.Def_GaussianEllipticWickTuran_9NCB4D

open GaussianEllipticWickTuran

theorem solution : srgBWitnessMatches 100 22 2 (-8) 22 16 25 := by decide
