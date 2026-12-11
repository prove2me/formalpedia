-- Prove2me | solution 2 for YMStringTension.cert_d5_su2_b0024
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T14:57:32.331987+00:00
-- url     : https://prove2.me/submissions/6d200fd9-8487-4f11-ae60-db653b10fba5

import Definitions.hex_31.hex_3c.Def_StringTensionCerts_903B6R

open YMStringTension

theorem solution : certValid 5 1 6 723491 3235 = true := by decide
