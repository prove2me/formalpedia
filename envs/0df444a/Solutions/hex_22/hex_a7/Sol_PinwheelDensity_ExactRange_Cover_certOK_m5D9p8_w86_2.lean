-- Prove2me | solution 2 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p8_w86
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T11:13:23.787601+00:00
-- url     : https://prove2.me/submissions/925dcfdc-61b7-4965-801d-ee880700be91

import Mathlib
import Definitions.hex_89.hex_4a.Def_PinwheelDensity_ExactRange_Schedulable
import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck
import Definitions.hex_f4.hex_6f.Def_PinwheelDensity_ExactRange_Cert_m5D9p8_w86
set_option maxRecDepth 50000
set_option maxHeartbeats 2000000
open PinwheelDensity.ExactRange.Cover
theorem solution :
    btOK certM5D9p8W86 = true := by
  first | rfl | decide
