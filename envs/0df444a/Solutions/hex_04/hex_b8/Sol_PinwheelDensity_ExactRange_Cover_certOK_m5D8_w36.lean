-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D8_w36
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T00:52:28.601226+00:00
-- url     : https://prove2.me/submissions/8449a21f-897a-458f-bbab-0570b9c72f57

import Definitions.hex_44.hex_28.Def_PinwheelDensity_ExactRange_Cert_m5D8_w36

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D8W36 = true := by decide +kernel
