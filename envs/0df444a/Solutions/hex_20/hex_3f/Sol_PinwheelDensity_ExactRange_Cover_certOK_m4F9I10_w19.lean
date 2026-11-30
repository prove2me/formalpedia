-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I10_w19
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T22:42:54.840469+00:00
-- url     : https://prove2.me/submissions/8e1edc37-cf15-40f5-88f0-7d2f6bb0b069

import Definitions.hex_fc.hex_39.Def_PinwheelDensity_ExactRange_Cert_m4F9I10_w19

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4F9I10W19 = true := by decide +kernel
