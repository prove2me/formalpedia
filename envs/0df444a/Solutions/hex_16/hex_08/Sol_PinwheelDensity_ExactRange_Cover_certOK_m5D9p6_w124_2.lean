-- Prove2me | solution 2 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p6_w124
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T11:23:25.023858+00:00
-- url     : https://prove2.me/submissions/3a0aed42-b0e9-486c-811c-8ec2c32af6ca

import Mathlib
import Definitions.hex_89.hex_4a.Def_PinwheelDensity_ExactRange_Schedulable
import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck
import Definitions.hex_c5.hex_38.Def_PinwheelDensity_ExactRange_Cert_m5D9p6_w124
set_option maxRecDepth 50000
set_option maxHeartbeats 2000000
open PinwheelDensity.ExactRange.Cover
theorem solution :
    btOK certM5D9p6W124 = true := by
  first | rfl | decide
