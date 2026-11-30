-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p8_w176
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T20:26:05.03169+00:00
-- url     : https://prove2.me/submissions/0f0fc16e-2251-4b87-be7b-937bc0b023c3

import Definitions.hex_98.hex_f5.Def_PinwheelDensity_ExactRange_Cert_m5D9p8_w176

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p8W176 = true := by decide +kernel
