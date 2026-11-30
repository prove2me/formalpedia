-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D8_w62
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T00:55:18.987083+00:00
-- url     : https://prove2.me/submissions/551ca691-3ac1-4981-8654-75d826997009

import Definitions.hex_e3.hex_64.Def_PinwheelDensity_ExactRange_Cert_m5D8_w62

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D8W62 = true := by decide +kernel
