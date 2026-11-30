-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p8_w12
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T20:29:01.010601+00:00
-- url     : https://prove2.me/submissions/3b108500-ce22-4a3b-b079-483de0b3881e

import Definitions.hex_13.hex_3c.Def_PinwheelDensity_ExactRange_Cert_m5D9p8_w12

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p8W12 = true := by decide +kernel
