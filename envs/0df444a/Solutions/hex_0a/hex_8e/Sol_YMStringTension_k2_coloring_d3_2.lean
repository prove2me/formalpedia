-- Prove2me | solution 2 for YMStringTension.k2_coloring_d3
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T14:51:57.848638+00:00
-- url     : https://prove2.me/submissions/9d6d4f40-cc2d-459f-91b2-9cb5bf9f6feb

import Definitions.hex_31.hex_3c.Def_StringTensionCerts_903B6R

open YMStringTension

theorem solution : checkK2Coloring 3 = true := by decide
