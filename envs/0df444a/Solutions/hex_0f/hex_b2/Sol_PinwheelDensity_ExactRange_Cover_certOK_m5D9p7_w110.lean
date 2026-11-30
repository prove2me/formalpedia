-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p7_w110
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T21:39:46.829724+00:00
-- url     : https://prove2.me/submissions/c5e8d68b-9d92-4ad9-9075-5a93bba89daa

import Definitions.hex_c4.hex_00.Def_PinwheelDensity_ExactRange_Cert_m5D9p7_w110

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p7W110 = true := by decide +kernel
