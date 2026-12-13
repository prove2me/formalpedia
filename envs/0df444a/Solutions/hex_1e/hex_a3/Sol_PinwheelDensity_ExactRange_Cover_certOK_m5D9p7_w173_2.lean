-- Prove2me | solution 2 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p7_w173
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T11:22:13.270734+00:00
-- url     : https://prove2.me/submissions/84c34599-e332-4c66-a5ae-f713adf35e43

import Mathlib
import Definitions.hex_89.hex_4a.Def_PinwheelDensity_ExactRange_Schedulable
import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck
import Definitions.hex_0f.hex_df.Def_PinwheelDensity_ExactRange_Cert_m5D9p7_w173
set_option maxRecDepth 50000
set_option maxHeartbeats 2000000
open PinwheelDensity.ExactRange.Cover
theorem solution :
    btOK certM5D9p7W173 = true := by
  first | rfl | decide
