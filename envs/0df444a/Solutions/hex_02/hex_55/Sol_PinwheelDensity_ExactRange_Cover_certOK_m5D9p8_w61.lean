-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p8_w61
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T20:35:37.38607+00:00
-- url     : https://prove2.me/submissions/59b5c66b-a7a1-452b-b437-b20fb9dbf105

import Definitions.hex_e1.hex_b4.Def_PinwheelDensity_ExactRange_Cert_m5D9p8_w61

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p8W61 = true := by decide +kernel
