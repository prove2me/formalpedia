-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p5b_w39
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T13:18:38.185253+00:00
-- url     : https://prove2.me/submissions/78962fcf-7edc-4b33-8499-788cc0862665

import Definitions.hex_a6.hex_02.Def_PinwheelDensity_ExactRange_Cert_m5D9p5b_w39

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p5bW39 = true := by decide +kernel
