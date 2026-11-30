-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p8_w82
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T20:25:48.75889+00:00
-- url     : https://prove2.me/submissions/3bb45af6-5fae-45ee-8208-835657b35df8

import Definitions.hex_0b.hex_6c.Def_PinwheelDensity_ExactRange_Cert_m5D9p8_w82

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p8W82 = true := by decide +kernel
