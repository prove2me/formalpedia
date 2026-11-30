-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p8_w32
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T20:29:14.112981+00:00
-- url     : https://prove2.me/submissions/8ef15a0a-65dc-4713-92b9-43197b80e8f9

import Definitions.hex_b7.hex_13.Def_PinwheelDensity_ExactRange_Cert_m5D9p8_w32

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p8W32 = true := by decide +kernel
