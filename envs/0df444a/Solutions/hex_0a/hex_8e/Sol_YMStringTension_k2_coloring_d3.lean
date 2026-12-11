-- Prove2me | solution 1 for YMStringTension.k2_coloring_d3
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T14:50:53.723941+00:00
-- url     : https://prove2.me/submissions/671916db-974b-4cdc-aa7c-aeb7055b6a8a

import Definitions.hex_31.hex_3c.Def_StringTensionCerts_903B6R

open YMStringTension

theorem solution : checkK2Coloring 3 = true := by decide
