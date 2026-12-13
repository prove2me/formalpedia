-- Prove2me | solution 2 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p5b_w65
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T11:26:14.20977+00:00
-- url     : https://prove2.me/submissions/473d2aa4-2e0a-4333-a2d7-745819e61452

import Mathlib
import Definitions.hex_89.hex_4a.Def_PinwheelDensity_ExactRange_Schedulable
import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck
import Definitions.hex_55.hex_a6.Def_PinwheelDensity_ExactRange_Cert_m5D9p5b_w65
set_option maxRecDepth 50000
set_option maxHeartbeats 2000000
open PinwheelDensity.ExactRange.Cover
theorem solution :
    btOK certM5D9p5bW65 = true := by
  first | rfl | decide
