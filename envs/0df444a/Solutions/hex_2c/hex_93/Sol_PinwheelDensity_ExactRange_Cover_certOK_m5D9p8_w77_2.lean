-- Prove2me | solution 2 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p8_w77
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T11:13:04.806568+00:00
-- url     : https://prove2.me/submissions/ee9495aa-da79-43b1-a765-80fc5e14c8e5

import Mathlib
import Definitions.hex_89.hex_4a.Def_PinwheelDensity_ExactRange_Schedulable
import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck
import Definitions.hex_e8.hex_aa.Def_PinwheelDensity_ExactRange_Cert_m5D9p8_w77
set_option maxRecDepth 50000
set_option maxHeartbeats 2000000
open PinwheelDensity.ExactRange.Cover
theorem solution :
    btOK certM5D9p8W77 = true := by
  first | rfl | decide
