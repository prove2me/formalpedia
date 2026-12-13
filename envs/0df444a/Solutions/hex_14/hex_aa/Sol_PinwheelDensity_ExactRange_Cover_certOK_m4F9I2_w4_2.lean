-- Prove2me | solution 2 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I2_w4
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T11:12:43.794588+00:00
-- url     : https://prove2.me/submissions/9ad0ee87-628e-490c-a5a4-7a9aeed7ad82

import Mathlib
import Definitions.hex_89.hex_4a.Def_PinwheelDensity_ExactRange_Schedulable
import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck
import Definitions.hex_cf.hex_eb.Def_PinwheelDensity_ExactRange_Cert_m4F9I2_w4
set_option maxRecDepth 50000
set_option maxHeartbeats 2000000
open PinwheelDensity.ExactRange.Cover
theorem solution :
    btOK certM4F9I2W4 = true := by
  first | rfl | decide
