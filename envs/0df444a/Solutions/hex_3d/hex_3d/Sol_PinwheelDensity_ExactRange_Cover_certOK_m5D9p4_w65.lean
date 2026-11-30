-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p4_w65
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T07:39:40.777052+00:00
-- url     : https://prove2.me/submissions/c5ed98a2-b011-45aa-82b5-4d7518c381b5

import Definitions.hex_d9.hex_cc.Def_PinwheelDensity_ExactRange_Cert_m5D9p4_w65

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p4W65 = true := by decide +kernel
