-- Prove2me | solution 1 for GaussianEllipticWickTuran.srg_petersen_saturation
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T03:05:29.101623+00:00
-- url     : https://prove2.me/submissions/5c57645f-c901-4764-95db-c74ea69386b1

import Definitions.hex_99.hex_e6.Def_GaussianEllipticWickTuran_9NCB4D

open GaussianEllipticWickTuran

theorem solution : srgBWitnessMatches 10 3 1 (-2) 4 8 15 := by decide
