-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p4_w76
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T07:56:39.126134+00:00
-- url     : https://prove2.me/submissions/5ed7fcf5-6fa0-4d54-9f6c-9ec32e0590fc

import Definitions.hex_ae.hex_54.Def_PinwheelDensity_ExactRange_Cert_m5D9p4_w76

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p4W76 = true := by decide +kernel
