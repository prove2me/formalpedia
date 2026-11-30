-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I10_w46
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T22:43:12.606464+00:00
-- url     : https://prove2.me/submissions/304a8081-89fd-4050-82b0-63d849303ab5

import Definitions.hex_ed.hex_c6.Def_PinwheelDensity_ExactRange_Cert_m4F9I10_w46

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4F9I10W46 = true := by decide +kernel
