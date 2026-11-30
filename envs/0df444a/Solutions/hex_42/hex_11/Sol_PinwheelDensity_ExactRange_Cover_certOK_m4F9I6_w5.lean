-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I6_w5
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T22:04:01.991125+00:00
-- url     : https://prove2.me/submissions/65cfa079-f715-4222-b7a7-63fdd989cd0d

import Definitions.hex_fc.hex_9a.Def_PinwheelDensity_ExactRange_Cert_m4F9I6_w5

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4F9I6W5 = true := by decide +kernel
