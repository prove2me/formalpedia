-- Prove2me | solution 2 for GaussianEllipticWickTuran.srg_m22_saturation
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T03:06:26.259704+00:00
-- url     : https://prove2.me/submissions/b7379002-ca49-40e6-ae54-e746c1378f3f

import Definitions.hex_99.hex_e6.Def_GaussianEllipticWickTuran_9NCB4D

open GaussianEllipticWickTuran

theorem solution : srgBWitnessMatches 77 16 2 (-6) 21 27 44 := by
  unfold srgBWitnessMatches; decide
