-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p5b_w38
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T13:13:12.488743+00:00
-- url     : https://prove2.me/submissions/4c678f1e-5b2f-4552-9b0e-8a809d785daa

import Definitions.hex_d4.hex_eb.Def_PinwheelDensity_ExactRange_Cert_m5D9p5b_w38

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p5bW38 = true := by decide +kernel
