-- Prove2me | solution 2 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p4_w15
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T11:14:54.426153+00:00
-- url     : https://prove2.me/submissions/8e13fb80-b6a9-481e-9c27-7cb9e3e0fafa

import Mathlib
import Definitions.hex_89.hex_4a.Def_PinwheelDensity_ExactRange_Schedulable
import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck
import Definitions.hex_7d.hex_da.Def_PinwheelDensity_ExactRange_Cert_m5D9p4_w15
set_option maxRecDepth 50000
set_option maxHeartbeats 2000000
open PinwheelDensity.ExactRange.Cover
theorem solution :
    btOK certM5D9p4W15 = true := by
  first | rfl | decide
