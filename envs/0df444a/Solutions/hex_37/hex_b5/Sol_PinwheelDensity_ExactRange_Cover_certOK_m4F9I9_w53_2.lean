-- Prove2me | solution 2 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I9_w53
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T11:16:50.257587+00:00
-- url     : https://prove2.me/submissions/e15c1e85-2667-4bf8-91cc-29fa360a39fd

import Mathlib
import Definitions.hex_89.hex_4a.Def_PinwheelDensity_ExactRange_Schedulable
import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck
import Definitions.hex_27.hex_3c.Def_PinwheelDensity_ExactRange_Cert_m4F9I9_w53
set_option maxRecDepth 50000
set_option maxHeartbeats 2000000
open PinwheelDensity.ExactRange.Cover
theorem solution :
    btOK certM4F9I9W53 = true := by
  first | rfl | decide
