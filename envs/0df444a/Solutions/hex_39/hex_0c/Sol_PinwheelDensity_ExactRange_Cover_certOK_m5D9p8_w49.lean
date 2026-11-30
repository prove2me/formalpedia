-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p8_w49
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T20:26:04.778442+00:00
-- url     : https://prove2.me/submissions/f2fc4b87-b9db-41c5-aa31-06eb4760d558

import Definitions.hex_86.hex_cb.Def_PinwheelDensity_ExactRange_Cert_m5D9p8_w49

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p8W49 = true := by decide +kernel
