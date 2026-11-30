-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p4_w92
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T07:40:55.104325+00:00
-- url     : https://prove2.me/submissions/7fcfba3a-9322-4c98-bb66-1a4fec05482c

import Definitions.hex_0d.hex_d6.Def_PinwheelDensity_ExactRange_Cert_m5D9p4_w92

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p4W92 = true := by decide +kernel
