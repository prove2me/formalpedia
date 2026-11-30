-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p7_w63
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T21:39:49.357411+00:00
-- url     : https://prove2.me/submissions/2a793abd-820e-4ab1-b935-d118e8256dcc

import Definitions.hex_f0.hex_c0.Def_PinwheelDensity_ExactRange_Cert_m5D9p7_w63

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p7W63 = true := by decide +kernel
