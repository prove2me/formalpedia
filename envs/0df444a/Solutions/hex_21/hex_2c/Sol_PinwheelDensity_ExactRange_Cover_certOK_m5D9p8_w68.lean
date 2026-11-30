-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p8_w68
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T20:26:03.065725+00:00
-- url     : https://prove2.me/submissions/2862fc34-bebf-44ac-8a2b-acc9e8070d3c

import Definitions.hex_aa.hex_49.Def_PinwheelDensity_ExactRange_Cert_m5D9p8_w68

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p8W68 = true := by decide +kernel
