-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p9_w14
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T04:48:28.194358+00:00
-- url     : https://prove2.me/submissions/a82e40b3-5d3d-42ab-83c3-8517a0f44f26

import Definitions.hex_f6.hex_dc.Def_PinwheelDensity_ExactRange_Cert_m5D9p9_w14

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p9W14 = true := by decide +kernel
