-- Prove2me | solution 4 for SLkWildCore.z4_socle_checkerboard_half_wild
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T01:58:43.773271+00:00
-- url     : https://prove2.me/submissions/1dcd7d9a-1fa1-49f1-96fe-868e8bcbfdf7

import Definitions.hex_3f.hex_40.Def_SLkWildCore_869AMT

open SLkWildCore SLkWildCore.C8Config
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution : checkZ4Half = true := by
  first | rfl | decide
