-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p5b_w101
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T13:13:12.449807+00:00
-- url     : https://prove2.me/submissions/2a2ced65-cb25-47f9-96bb-d7176a7ae96c

import Definitions.hex_84.hex_e7.Def_PinwheelDensity_ExactRange_Cert_m5D9p5b_w101

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p5bW101 = true := by decide +kernel
