-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I3b_w41
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T14:31:51.355637+00:00
-- url     : https://prove2.me/submissions/fd23300c-10d2-4907-a320-fc555e2c55ff

import Definitions.hex_39.hex_9f.Def_PinwheelDensity_ExactRange_Cert_m4F9I3b_w41

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4F9I3bW41 = true := by decide +kernel
