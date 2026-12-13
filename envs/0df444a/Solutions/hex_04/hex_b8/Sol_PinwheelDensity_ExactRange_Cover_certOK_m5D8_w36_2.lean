-- Prove2me | solution 2 for PinwheelDensity.ExactRange.Cover.certOK_m5D8_w36
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T11:12:18.200639+00:00
-- url     : https://prove2.me/submissions/fd836b74-5dcc-4027-b373-524c9702b2d5

import Mathlib
import Definitions.hex_89.hex_4a.Def_PinwheelDensity_ExactRange_Schedulable
import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck
import Definitions.hex_44.hex_28.Def_PinwheelDensity_ExactRange_Cert_m5D8_w36
set_option maxRecDepth 50000
set_option maxHeartbeats 2000000
open PinwheelDensity.ExactRange.Cover
theorem solution :
    btOK certM5D8W36 = true := by
  first | rfl | decide
