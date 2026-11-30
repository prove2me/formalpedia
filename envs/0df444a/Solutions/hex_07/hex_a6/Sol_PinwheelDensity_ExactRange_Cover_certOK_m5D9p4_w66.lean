-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p4_w66
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T08:04:45.158575+00:00
-- url     : https://prove2.me/submissions/cb9d6ddc-bed0-477f-934b-aa9b38673d96

import Definitions.hex_ca.hex_d9.Def_PinwheelDensity_ExactRange_Cert_m5D9p4_w66

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p4W66 = true := by decide +kernel
