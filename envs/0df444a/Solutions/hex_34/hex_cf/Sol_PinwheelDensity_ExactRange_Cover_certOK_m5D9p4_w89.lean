-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p4_w89
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T07:25:50.752728+00:00
-- url     : https://prove2.me/submissions/74cea8fe-dfa4-42be-b758-a5b7bee199f3

import Definitions.hex_7e.hex_73.Def_PinwheelDensity_ExactRange_Cert_m5D9p4_w89

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p4W89 = true := by decide +kernel
