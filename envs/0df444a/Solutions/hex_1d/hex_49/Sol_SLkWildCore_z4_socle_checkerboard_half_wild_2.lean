-- Prove2me | solution 2 for SLkWildCore.z4_socle_checkerboard_half_wild
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T21:23:14.184247+00:00
-- url     : https://prove2.me/submissions/a624c088-81b1-40b8-9296-4ca91ffdc8cd

import Definitions.hex_3f.hex_40.Def_SLkWildCore_869AMT

open SLkWildCore SLkWildCore.C8Config

theorem solution : checkZ4Half = true := by decide
