-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I3b_w21
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T14:59:55.09307+00:00
-- url     : https://prove2.me/submissions/46000301-a0d8-4f62-8d42-a26b4700337d

import Definitions.hex_e8.hex_9f.Def_PinwheelDensity_ExactRange_Cert_m4F9I3b_w21

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4F9I3bW21 = true := by decide +kernel
