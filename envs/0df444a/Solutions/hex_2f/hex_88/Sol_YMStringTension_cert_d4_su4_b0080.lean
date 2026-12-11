-- Prove2me | solution 1 for YMStringTension.cert_d4_su4_b0080
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T14:53:41.129557+00:00
-- url     : https://prove2.me/submissions/c869d4b9-adcd-49b5-ad5e-27468ba0ee07

import Definitions.hex_31.hex_3c.Def_StringTensionCerts_903B6R

open YMStringTension

theorem solution : certValid 4 1 6 716983 3326 = true := by decide +kernel
