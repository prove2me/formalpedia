-- Prove2me | solution 2 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I10_w13
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T11:26:10.254994+00:00
-- url     : https://prove2.me/submissions/4924a4e5-414e-4905-972d-0f5b6f7e579d

import Mathlib
import Definitions.hex_89.hex_4a.Def_PinwheelDensity_ExactRange_Schedulable
import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck
import Definitions.hex_72.hex_2a.Def_PinwheelDensity_ExactRange_Cert_m4F9I10_w13
set_option maxRecDepth 50000
set_option maxHeartbeats 2000000
open PinwheelDensity.ExactRange.Cover
theorem solution :
    btOK certM4F9I10W13 = true := by
  first | rfl | decide
