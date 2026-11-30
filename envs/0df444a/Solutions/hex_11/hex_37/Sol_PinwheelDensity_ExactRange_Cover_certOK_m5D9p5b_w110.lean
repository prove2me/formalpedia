-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p5b_w110
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T13:46:31.204682+00:00
-- url     : https://prove2.me/submissions/718c3868-4694-4fad-a839-123fa0e127f2

import Definitions.hex_5d.hex_10.Def_PinwheelDensity_ExactRange_Cert_m5D9p5b_w110

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p5bW110 = true := by decide +kernel
