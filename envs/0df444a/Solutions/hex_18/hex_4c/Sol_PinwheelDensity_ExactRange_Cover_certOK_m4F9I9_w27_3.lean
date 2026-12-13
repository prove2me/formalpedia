-- Prove2me | solution 3 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I9_w27
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T11:16:50.674783+00:00
-- url     : https://prove2.me/submissions/ba8e1a64-51e7-40cf-b1df-53f75459f63c

import Mathlib
import Definitions.hex_89.hex_4a.Def_PinwheelDensity_ExactRange_Schedulable
import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck
import Definitions.hex_58.hex_5c.Def_PinwheelDensity_ExactRange_Cert_m4F9I9_w27
set_option maxRecDepth 50000
set_option maxHeartbeats 2000000
open PinwheelDensity.ExactRange.Cover
theorem solution :
    btOK certM4F9I9W27 = true := by
  first | rfl | decide
