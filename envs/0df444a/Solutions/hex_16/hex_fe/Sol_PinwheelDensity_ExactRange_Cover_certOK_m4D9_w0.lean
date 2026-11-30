-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4D9_w0
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T00:35:59.108578+00:00
-- url     : https://prove2.me/submissions/335f8256-8d3b-4b1b-a842-6d884d14f964

import Definitions.hex_3e.hex_71.Def_PinwheelDensity_ExactRange_Cert_m4D9_w0

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4D9W0 = true := by decide +kernel
