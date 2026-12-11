-- Prove2me | solution 1 for AirrF39SrgSedentariness.cert_clebsch
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T08:29:59.086361+00:00
-- url     : https://prove2.me/submissions/9bbc0b4e-f87c-4cad-b678-657f994f2fe7

import Definitions.hex_37.hex_29.Def_SrgSedentarinessCore_82691G

open AirrF39SrgSedentariness

theorem solution : isSedentaryIntegralSrgNat 16 5 10 5 1 3 = true := by decide
