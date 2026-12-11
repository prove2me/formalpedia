-- Prove2me | solution 1 for AirrF39SrgSedentariness.cert_paley9
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T08:30:39.016007+00:00
-- url     : https://prove2.me/submissions/2aa52de5-711b-4fc4-a8fe-accdafc63e0c

import Definitions.hex_37.hex_29.Def_SrgSedentarinessCore_82691G

open AirrF39SrgSedentariness

theorem solution : isSedentaryIntegralSrgNat 9 4 4 4 1 2 = true := by decide
