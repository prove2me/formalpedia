-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p5b_w148
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T13:13:12.742701+00:00
-- url     : https://prove2.me/submissions/35856c35-2725-4f57-8981-84aa58dc29b9

import Definitions.hex_39.hex_68.Def_PinwheelDensity_ExactRange_Cert_m5D9p5b_w148

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p5bW148 = true := by decide +kernel
