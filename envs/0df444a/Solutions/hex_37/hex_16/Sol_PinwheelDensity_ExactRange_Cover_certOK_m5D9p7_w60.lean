-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p7_w60
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T21:39:48.175428+00:00
-- url     : https://prove2.me/submissions/1d38303e-261a-4c7f-9eb2-8f5fceb02800

import Definitions.hex_19.hex_0e.Def_PinwheelDensity_ExactRange_Cert_m5D9p7_w60

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p7W60 = true := by decide +kernel
