-- Prove2me | solution 2 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p8_w211
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T11:22:14.989287+00:00
-- url     : https://prove2.me/submissions/cb7fc9a7-d549-48c7-a69f-8ce95489fd25

import Mathlib
import Definitions.hex_89.hex_4a.Def_PinwheelDensity_ExactRange_Schedulable
import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck
import Definitions.hex_27.hex_10.Def_PinwheelDensity_ExactRange_Cert_m5D9p8_w211
set_option maxRecDepth 50000
set_option maxHeartbeats 2000000
open PinwheelDensity.ExactRange.Cover
theorem solution :
    btOK certM5D9p8W211 = true := by
  first | rfl | decide
