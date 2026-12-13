-- Prove2me | solution 2 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I9_w46
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T11:15:44.008753+00:00
-- url     : https://prove2.me/submissions/4c1933e7-1700-48ee-805e-62fc888f8578

import Mathlib
import Definitions.hex_89.hex_4a.Def_PinwheelDensity_ExactRange_Schedulable
import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck
import Definitions.hex_b4.hex_ca.Def_PinwheelDensity_ExactRange_Cert_m4F9I9_w46
set_option maxRecDepth 50000
set_option maxHeartbeats 2000000
open PinwheelDensity.ExactRange.Cover
theorem solution :
    btOK certM4F9I9W46 = true := by
  first | rfl | decide
