-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I11_w0
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T21:41:18.723627+00:00
-- url     : https://prove2.me/submissions/4bc04af3-fbc0-4220-b38e-f386409c5e86

import Definitions.hex_df.hex_8a.Def_PinwheelDensity_ExactRange_Cert_m4F9I11_w0

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4F9I11W0 = true := by decide +kernel
