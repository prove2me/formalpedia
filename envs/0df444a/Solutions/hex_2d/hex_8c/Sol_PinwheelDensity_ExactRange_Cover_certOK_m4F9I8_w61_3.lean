-- Prove2me | solution 3 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I8_w61
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T11:16:51.260125+00:00
-- url     : https://prove2.me/submissions/7f3f0770-0fbf-4a3d-9a36-29950c802a10

import Mathlib
import Definitions.hex_89.hex_4a.Def_PinwheelDensity_ExactRange_Schedulable
import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck
import Definitions.hex_14.hex_b1.Def_PinwheelDensity_ExactRange_Cert_m4F9I8_w61
set_option maxRecDepth 50000
set_option maxHeartbeats 2000000
open PinwheelDensity.ExactRange.Cover
theorem solution :
    btOK certM4F9I8W61 = true := by
  first | rfl | decide
