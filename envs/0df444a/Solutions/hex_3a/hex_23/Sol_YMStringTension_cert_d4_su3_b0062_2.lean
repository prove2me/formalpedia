-- Prove2me | solution 2 for YMStringTension.cert_d4_su3_b0062
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T14:56:19.054856+00:00
-- url     : https://prove2.me/submissions/e5fc36e4-1781-4ea3-981f-6d0f8c8fbea3

import Definitions.hex_31.hex_3c.Def_StringTensionCerts_903B6R

open YMStringTension

theorem solution : certValid 4 1 6 720716 3274 = true := by decide
