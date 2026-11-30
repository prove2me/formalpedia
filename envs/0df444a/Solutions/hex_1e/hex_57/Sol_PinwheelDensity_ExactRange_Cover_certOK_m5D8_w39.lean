-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D8_w39
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T01:54:23.254616+00:00
-- url     : https://prove2.me/submissions/1a90c5a0-84a6-4b02-a790-dbde2c089ad2

import Definitions.hex_a8.hex_fe.Def_PinwheelDensity_ExactRange_Cert_m5D8_w39

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D8W39 = true := by decide +kernel
