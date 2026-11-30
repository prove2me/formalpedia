-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p7_w155
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T21:41:25.07232+00:00
-- url     : https://prove2.me/submissions/da922f23-9a24-4c52-9ad2-b9f1554d2f7b

import Definitions.hex_ff.hex_b6.Def_PinwheelDensity_ExactRange_Cert_m5D9p7_w155

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p7W155 = true := by decide +kernel
