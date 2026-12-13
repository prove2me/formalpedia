-- Prove2me | solution 2 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p7_w93
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T11:13:01.781629+00:00
-- url     : https://prove2.me/submissions/1c41b06b-f00f-4869-8eaa-b58b25ce41f1

import Mathlib
import Definitions.hex_89.hex_4a.Def_PinwheelDensity_ExactRange_Schedulable
import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck
import Definitions.hex_09.hex_ae.Def_PinwheelDensity_ExactRange_Cert_m5D9p7_w93
set_option maxRecDepth 50000
set_option maxHeartbeats 2000000
open PinwheelDensity.ExactRange.Cover
theorem solution :
    btOK certM5D9p7W93 = true := by
  first | rfl | decide
