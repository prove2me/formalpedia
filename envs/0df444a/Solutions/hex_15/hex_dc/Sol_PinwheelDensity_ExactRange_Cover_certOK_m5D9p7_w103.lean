-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p7_w103
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T21:42:47.603224+00:00
-- url     : https://prove2.me/submissions/a627a66d-c825-4dad-a880-2b532ff3a5a3

import Definitions.hex_3b.hex_54.Def_PinwheelDensity_ExactRange_Cert_m5D9p7_w103

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p7W103 = true := by decide +kernel
