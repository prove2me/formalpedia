-- Prove2me | solution 3 for PinwheelDensity.ExactRange.Cover.certOK_m4D9_w6
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T11:12:16.179961+00:00
-- url     : https://prove2.me/submissions/cd136eed-af49-4c00-9585-12d27c97f081

import Mathlib
import Definitions.hex_89.hex_4a.Def_PinwheelDensity_ExactRange_Schedulable
import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck
import Definitions.hex_0c.hex_13.Def_PinwheelDensity_ExactRange_Cert_m4D9_w6
set_option maxRecDepth 50000
set_option maxHeartbeats 2000000
open PinwheelDensity.ExactRange.Cover
theorem solution :
    btOK certM4D9W6 = true := by
  first | rfl | decide
