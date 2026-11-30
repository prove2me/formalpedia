-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p6_w69
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T14:05:24.219132+00:00
-- url     : https://prove2.me/submissions/71c25552-1876-4e1f-924b-1b67a36df80e

import Definitions.hex_13.hex_ef.Def_PinwheelDensity_ExactRange_Cert_m5D9p6_w69

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p6W69 = true := by decide +kernel
