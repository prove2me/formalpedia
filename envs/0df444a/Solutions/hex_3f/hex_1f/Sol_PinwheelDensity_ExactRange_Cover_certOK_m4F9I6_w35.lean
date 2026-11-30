-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I6_w35
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T22:04:01.875774+00:00
-- url     : https://prove2.me/submissions/4f3c9d8d-9e8d-4f48-83a1-0c2c3a8191fb

import Definitions.hex_65.hex_89.Def_PinwheelDensity_ExactRange_Cert_m4F9I6_w35

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4F9I6W35 = true := by decide +kernel
