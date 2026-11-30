-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p5_w41
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T10:30:10.369549+00:00
-- url     : https://prove2.me/submissions/e67219bf-4118-4fac-877c-c92eaceefb28

import Definitions.hex_fe.hex_51.Def_PinwheelDensity_ExactRange_Cert_m5D9p5_w41

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p5W41 = true := by decide +kernel
