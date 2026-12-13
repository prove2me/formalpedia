-- Prove2me | solution 2 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p7_w92
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T11:13:01.991311+00:00
-- url     : https://prove2.me/submissions/202254ff-0a1c-4249-84ef-cd5c27eb8941

import Mathlib
import Definitions.hex_89.hex_4a.Def_PinwheelDensity_ExactRange_Schedulable
import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck
import Definitions.hex_00.hex_77.Def_PinwheelDensity_ExactRange_Cert_m5D9p7_w92
set_option maxRecDepth 50000
set_option maxHeartbeats 2000000
open PinwheelDensity.ExactRange.Cover
theorem solution :
    btOK certM5D9p7W92 = true := by
  first | rfl | decide
