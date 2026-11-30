-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I7_w23
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T22:21:21.178633+00:00
-- url     : https://prove2.me/submissions/173f9d6f-fec0-4499-895d-5fb4c011b401

import Definitions.hex_16.hex_99.Def_PinwheelDensity_ExactRange_Cert_m4F9I7_w23

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4F9I7W23 = true := by decide +kernel
