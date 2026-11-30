-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p8_w187
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T20:34:01.122493+00:00
-- url     : https://prove2.me/submissions/64b8c5b6-ecfa-4ccd-9a28-b838bfdb7a24

import Definitions.hex_3c.hex_ad.Def_PinwheelDensity_ExactRange_Cert_m5D9p8_w187

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p8W187 = true := by decide +kernel
