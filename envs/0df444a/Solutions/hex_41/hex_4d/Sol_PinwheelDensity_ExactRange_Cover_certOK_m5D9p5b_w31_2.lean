-- Prove2me | solution 2 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p5b_w31
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T11:24:44.10764+00:00
-- url     : https://prove2.me/submissions/a5cd8513-9547-4d45-8c63-37eb1dbb266c

import Mathlib
import Definitions.hex_89.hex_4a.Def_PinwheelDensity_ExactRange_Schedulable
import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck
import Definitions.hex_09.hex_be.Def_PinwheelDensity_ExactRange_Cert_m5D9p5b_w31
set_option maxRecDepth 50000
set_option maxHeartbeats 2000000
open PinwheelDensity.ExactRange.Cover
theorem solution :
    btOK certM5D9p5bW31 = true := by
  first | rfl | decide
