-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p4_w87
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T07:27:40.700618+00:00
-- url     : https://prove2.me/submissions/da6c42bc-d1f8-4be2-b6e2-d6ae214eb72f

import Definitions.hex_1d.hex_56.Def_PinwheelDensity_ExactRange_Cert_m5D9p4_w87

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p4W87 = true := by decide +kernel
