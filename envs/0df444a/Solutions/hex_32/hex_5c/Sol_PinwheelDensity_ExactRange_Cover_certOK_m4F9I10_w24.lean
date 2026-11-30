-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I10_w24
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T22:42:33.245131+00:00
-- url     : https://prove2.me/submissions/92fa7d86-1047-426c-99c1-593555ba697e

import Definitions.hex_02.hex_83.Def_PinwheelDensity_ExactRange_Cert_m4F9I10_w24

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4F9I10W24 = true := by decide +kernel
