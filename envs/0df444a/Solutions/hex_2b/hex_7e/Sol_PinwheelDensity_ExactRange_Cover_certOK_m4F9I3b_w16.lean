-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I3b_w16
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T15:00:55.799383+00:00
-- url     : https://prove2.me/submissions/b4adf4a7-b857-42b0-9fec-157560fab577

import Definitions.hex_6f.hex_3f.Def_PinwheelDensity_ExactRange_Cert_m4F9I3b_w16

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4F9I3bW16 = true := by decide +kernel
