-- Prove2me | solution 2 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I9_w52
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T11:16:49.678472+00:00
-- url     : https://prove2.me/submissions/d7671c26-1845-4c2b-afbc-a5a86f4fc08f

import Mathlib
import Definitions.hex_89.hex_4a.Def_PinwheelDensity_ExactRange_Schedulable
import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck
import Definitions.hex_00.hex_9f.Def_PinwheelDensity_ExactRange_Cert_m4F9I9_w52
set_option maxRecDepth 50000
set_option maxHeartbeats 2000000
open PinwheelDensity.ExactRange.Cover
theorem solution :
    btOK certM4F9I9W52 = true := by
  first | rfl | decide
