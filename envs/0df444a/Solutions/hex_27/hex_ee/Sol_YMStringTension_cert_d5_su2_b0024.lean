-- Prove2me | solution 1 for YMStringTension.cert_d5_su2_b0024
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T14:52:37.168966+00:00
-- url     : https://prove2.me/submissions/ce78d8e7-a117-434e-af5c-01b49eedc3c7

import Definitions.hex_31.hex_3c.Def_StringTensionCerts_903B6R

open YMStringTension

theorem solution : certValid 5 1 6 723491 3235 = true := by decide +kernel
