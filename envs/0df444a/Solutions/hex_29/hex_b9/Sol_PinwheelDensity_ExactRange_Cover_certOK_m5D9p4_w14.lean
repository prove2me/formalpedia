-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p4_w14
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T07:39:41.594403+00:00
-- url     : https://prove2.me/submissions/4d3f0207-4137-4b86-b636-281a02d0dbec

import Definitions.hex_4b.hex_7d.Def_PinwheelDensity_ExactRange_Cert_m5D9p4_w14

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p4W14 = true := by decide +kernel
