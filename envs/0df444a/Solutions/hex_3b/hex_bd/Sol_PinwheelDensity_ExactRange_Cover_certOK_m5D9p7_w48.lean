-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p7_w48
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T21:42:53.181316+00:00
-- url     : https://prove2.me/submissions/5c0312c1-2867-4f2f-ab27-e2198b13549e

import Definitions.hex_4a.hex_4e.Def_PinwheelDensity_ExactRange_Cert_m5D9p7_w48

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p7W48 = true := by decide +kernel
