-- Prove2me | solution 1 for GaussianEllipticWickTuran.srg_gewirtz_saturation
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T03:06:14.09545+00:00
-- url     : https://prove2.me/submissions/012fd0d3-4d48-4dab-bbca-1efd17a6d9b8

import Definitions.hex_99.hex_e6.Def_GaussianEllipticWickTuran_9NCB4D

open GaussianEllipticWickTuran

theorem solution : srgBWitnessMatches 56 10 2 (-4) 20 4 7 := by decide
