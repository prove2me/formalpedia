-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p5b_w86
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T13:10:08.89906+00:00
-- url     : https://prove2.me/submissions/64315d4a-cfa3-4561-9544-11cabf18770e

import Definitions.hex_90.hex_78.Def_PinwheelDensity_ExactRange_Cert_m5D9p5b_w86

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p5bW86 = true := by decide +kernel
