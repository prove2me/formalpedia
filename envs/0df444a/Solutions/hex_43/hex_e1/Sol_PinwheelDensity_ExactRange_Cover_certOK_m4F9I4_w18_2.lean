-- Prove2me | solution 2 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I4_w18
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T11:14:05.607037+00:00
-- url     : https://prove2.me/submissions/982aeb17-6a3a-4f29-a099-9175672fdd15

import Mathlib
import Definitions.hex_89.hex_4a.Def_PinwheelDensity_ExactRange_Schedulable
import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck
import Definitions.hex_14.hex_95.Def_PinwheelDensity_ExactRange_Cert_m4F9I4_w18
set_option maxRecDepth 50000
set_option maxHeartbeats 2000000
open PinwheelDensity.ExactRange.Cover
theorem solution :
    btOK certM4F9I4W18 = true := by
  first | rfl | decide
