-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I12_w5
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T21:01:18.557232+00:00
-- url     : https://prove2.me/submissions/4d9d5df5-70ff-42db-8963-55f16394a82d

import Definitions.hex_60.hex_e5.Def_PinwheelDensity_ExactRange_Cert_m4F9I12_w5

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4F9I12W5 = true := by decide +kernel
