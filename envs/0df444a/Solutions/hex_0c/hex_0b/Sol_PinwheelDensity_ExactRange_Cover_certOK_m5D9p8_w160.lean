-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p8_w160
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T20:26:04.584798+00:00
-- url     : https://prove2.me/submissions/612d6427-71da-4aa7-be3f-336b1c6eb461

import Definitions.hex_c8.hex_1d.Def_PinwheelDensity_ExactRange_Cert_m5D9p8_w160

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p8W160 = true := by decide +kernel
