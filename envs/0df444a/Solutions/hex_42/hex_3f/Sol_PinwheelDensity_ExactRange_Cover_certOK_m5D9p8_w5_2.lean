-- Prove2me | solution 2 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p8_w5
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T11:12:36.601571+00:00
-- url     : https://prove2.me/submissions/4ff77b60-fd2e-4337-a124-e168d5a849fd

import Mathlib
import Definitions.hex_89.hex_4a.Def_PinwheelDensity_ExactRange_Schedulable
import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck
import Definitions.hex_e3.hex_71.Def_PinwheelDensity_ExactRange_Cert_m5D9p8_w5
set_option maxRecDepth 50000
set_option maxHeartbeats 2000000
open PinwheelDensity.ExactRange.Cover
theorem solution :
    btOK certM5D9p8W5 = true := by
  first | rfl | decide
