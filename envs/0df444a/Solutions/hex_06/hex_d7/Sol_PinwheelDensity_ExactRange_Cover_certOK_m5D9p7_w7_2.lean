-- Prove2me | solution 2 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p7_w7
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T11:12:35.983867+00:00
-- url     : https://prove2.me/submissions/afdc54b3-890c-4d58-abba-ccca438a625d

import Mathlib
import Definitions.hex_89.hex_4a.Def_PinwheelDensity_ExactRange_Schedulable
import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck
import Definitions.hex_98.hex_1c.Def_PinwheelDensity_ExactRange_Cert_m5D9p7_w7
set_option maxRecDepth 50000
set_option maxHeartbeats 2000000
open PinwheelDensity.ExactRange.Cover
theorem solution :
    btOK certM5D9p7W7 = true := by
  first | rfl | decide
