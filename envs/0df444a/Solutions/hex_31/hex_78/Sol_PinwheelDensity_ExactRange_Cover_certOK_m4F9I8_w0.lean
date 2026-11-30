-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I8_w0
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T00:31:28.583649+00:00
-- url     : https://prove2.me/submissions/2882fdf3-470d-4dd0-94f2-fdc230f5e788

import Definitions.hex_b0.hex_06.Def_PinwheelDensity_ExactRange_Cert_m4F9I8_w0

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4F9I8W0 = true := by decide +kernel
