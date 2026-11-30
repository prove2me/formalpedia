-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p7_w134
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T21:41:10.740595+00:00
-- url     : https://prove2.me/submissions/532db8bc-6d5b-4865-9458-9a209d391886

import Definitions.hex_60.hex_a7.Def_PinwheelDensity_ExactRange_Cert_m5D9p7_w134

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p7W134 = true := by decide +kernel
