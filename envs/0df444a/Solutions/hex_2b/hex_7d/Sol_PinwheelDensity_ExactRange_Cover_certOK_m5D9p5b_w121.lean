-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p5b_w121
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T13:13:12.364133+00:00
-- url     : https://prove2.me/submissions/bac4021a-b147-435d-8089-3004c9cc773c

import Definitions.hex_4c.hex_6e.Def_PinwheelDensity_ExactRange_Cert_m5D9p5b_w121

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p5bW121 = true := by decide +kernel
