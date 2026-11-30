-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I4_w9
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T19:08:16.595792+00:00
-- url     : https://prove2.me/submissions/73f0ee7d-663b-4e5d-8035-8285e820de00

import Definitions.hex_8d.hex_f1.Def_PinwheelDensity_ExactRange_Cert_m4F9I4_w9

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4F9I4W9 = true := by decide +kernel
