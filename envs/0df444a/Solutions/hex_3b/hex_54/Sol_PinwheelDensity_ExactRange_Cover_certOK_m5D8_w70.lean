-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D8_w70
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T01:30:15.385323+00:00
-- url     : https://prove2.me/submissions/88c97d2e-24a5-47dc-8be2-73b82696b5ba

import Definitions.hex_37.hex_ab.Def_PinwheelDensity_ExactRange_Cert_m5D8_w70

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D8W70 = true := by decide +kernel
