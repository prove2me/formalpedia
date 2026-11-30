-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p7_w79
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T21:39:46.805109+00:00
-- url     : https://prove2.me/submissions/e3524e65-8ba7-49a9-a5c4-0eb2919e0113

import Definitions.hex_74.hex_dd.Def_PinwheelDensity_ExactRange_Cert_m5D9p7_w79

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p7W79 = true := by decide +kernel
