-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p9_w4
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T04:12:11.378922+00:00
-- url     : https://prove2.me/submissions/d8112c99-f10b-46d0-811e-1ed66d486a36

import Definitions.hex_fb.hex_7c.Def_PinwheelDensity_ExactRange_Cert_m5D9p9_w4

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p9W4 = true := by decide +kernel
