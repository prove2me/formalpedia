-- Prove2me | solution 3 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I3b_w0
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T11:14:05.998194+00:00
-- url     : https://prove2.me/submissions/d499f3b7-2da8-4f9a-a659-4ba214b64321

import Mathlib
import Definitions.hex_89.hex_4a.Def_PinwheelDensity_ExactRange_Schedulable
import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck
import Definitions.hex_6c.hex_52.Def_PinwheelDensity_ExactRange_Cert_m4F9I3b_w0
set_option maxRecDepth 50000
set_option maxHeartbeats 2000000
open PinwheelDensity.ExactRange.Cover
theorem solution :
    btOK certM4F9I3bW0 = true := by
  first | rfl | decide
