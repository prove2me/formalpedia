-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p5b_w74
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T13:32:15.183675+00:00
-- url     : https://prove2.me/submissions/012c7d88-8cf0-4ac7-820d-f26ebec9f337

import Definitions.hex_f0.hex_a3.Def_PinwheelDensity_ExactRange_Cert_m5D9p5b_w74

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p5bW74 = true := by decide +kernel
