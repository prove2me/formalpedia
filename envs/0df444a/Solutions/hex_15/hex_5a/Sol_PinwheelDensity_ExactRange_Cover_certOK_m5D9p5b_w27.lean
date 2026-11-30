-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p5b_w27
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T13:37:35.488156+00:00
-- url     : https://prove2.me/submissions/a6e7a5c4-1103-4ee6-8279-a116c20e6a68

import Definitions.hex_69.hex_98.Def_PinwheelDensity_ExactRange_Cert_m5D9p5b_w27

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p5bW27 = true := by decide +kernel
