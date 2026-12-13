-- Prove2me | solution 2 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p7_w6
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T11:12:36.656031+00:00
-- url     : https://prove2.me/submissions/30027276-1046-4b4f-a5c3-f7f056c9134b

import Mathlib
import Definitions.hex_89.hex_4a.Def_PinwheelDensity_ExactRange_Schedulable
import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck
import Definitions.hex_e7.hex_b8.Def_PinwheelDensity_ExactRange_Cert_m5D9p7_w6
set_option maxRecDepth 50000
set_option maxHeartbeats 2000000
open PinwheelDensity.ExactRange.Cover
theorem solution :
    btOK certM5D9p7W6 = true := by
  first | rfl | decide
