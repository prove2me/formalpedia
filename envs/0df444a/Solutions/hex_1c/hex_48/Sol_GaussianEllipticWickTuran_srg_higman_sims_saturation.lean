-- Prove2me | solution 1 for GaussianEllipticWickTuran.srg_higman_sims_saturation
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T03:05:17.597704+00:00
-- url     : https://prove2.me/submissions/0893ec88-4614-4666-aaf1-6ef473f345bc

import Definitions.hex_99.hex_e6.Def_GaussianEllipticWickTuran_9NCB4D

open GaussianEllipticWickTuran

theorem solution : srgBWitnessMatches 100 22 2 (-8) 22 16 25 := by
  unfold srgBWitnessMatches; decide
