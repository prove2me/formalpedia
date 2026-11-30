-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I10_w33
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T22:42:39.651864+00:00
-- url     : https://prove2.me/submissions/167836cd-8966-42d8-b788-9f1bdbc8eef6

import Definitions.hex_d9.hex_67.Def_PinwheelDensity_ExactRange_Cert_m4F9I10_w33

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4F9I10W33 = true := by decide +kernel
