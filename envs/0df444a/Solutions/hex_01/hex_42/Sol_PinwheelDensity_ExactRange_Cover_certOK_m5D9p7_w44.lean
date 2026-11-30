-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p7_w44
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T21:39:49.423511+00:00
-- url     : https://prove2.me/submissions/0910df57-9f30-4d1e-b1fc-d8a33c2f4118

import Definitions.hex_47.hex_e0.Def_PinwheelDensity_ExactRange_Cert_m5D9p7_w44

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p7W44 = true := by decide +kernel
