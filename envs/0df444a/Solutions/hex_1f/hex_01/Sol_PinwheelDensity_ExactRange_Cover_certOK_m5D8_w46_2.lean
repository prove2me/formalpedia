-- Prove2me | solution 2 for PinwheelDensity.ExactRange.Cover.certOK_m5D8_w46
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T11:12:19.441509+00:00
-- url     : https://prove2.me/submissions/239e52c6-1b18-4cb8-bfd1-c6ff76838a20

import Mathlib
import Definitions.hex_89.hex_4a.Def_PinwheelDensity_ExactRange_Schedulable
import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck
import Definitions.hex_c0.hex_a3.Def_PinwheelDensity_ExactRange_Cert_m5D8_w46
set_option maxRecDepth 50000
set_option maxHeartbeats 2000000
open PinwheelDensity.ExactRange.Cover
theorem solution :
    btOK certM5D8W46 = true := by
  first | rfl | decide
