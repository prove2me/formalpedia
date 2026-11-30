-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p7_w133
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T21:39:49.618434+00:00
-- url     : https://prove2.me/submissions/4ac4a25a-b048-4315-94b7-f7629f39b10d

import Definitions.hex_3b.hex_8d.Def_PinwheelDensity_ExactRange_Cert_m5D9p7_w133

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p7W133 = true := by decide +kernel
