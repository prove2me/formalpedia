-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p7_w173
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T21:41:14.402913+00:00
-- url     : https://prove2.me/submissions/ab38f7ed-f218-44d0-b19a-0761b2d43e78

import Definitions.hex_0f.hex_df.Def_PinwheelDensity_ExactRange_Cert_m5D9p7_w173

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p7W173 = true := by decide +kernel
