-- Prove2me | solution 2 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p5b_w108
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T11:26:12.07946+00:00
-- url     : https://prove2.me/submissions/78019fba-e992-4de2-b7e9-f8d882a2c7c2

import Mathlib
import Definitions.hex_89.hex_4a.Def_PinwheelDensity_ExactRange_Schedulable
import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck
import Definitions.hex_cf.hex_f5.Def_PinwheelDensity_ExactRange_Cert_m5D9p5b_w108
set_option maxRecDepth 50000
set_option maxHeartbeats 2000000
open PinwheelDensity.ExactRange.Cover
theorem solution :
    btOK certM5D9p5bW108 = true := by
  first | rfl | decide
