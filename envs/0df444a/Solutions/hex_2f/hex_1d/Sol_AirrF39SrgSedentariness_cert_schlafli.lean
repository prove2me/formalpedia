-- Prove2me | solution 1 for AirrF39SrgSedentariness.cert_schlafli
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T08:31:16.923683+00:00
-- url     : https://prove2.me/submissions/a5095dcd-8b08-44ae-a806-80c552ba743f

import Definitions.hex_37.hex_29.Def_SrgSedentarinessCore_82691G

open AirrF39SrgSedentariness

theorem solution : isSedentaryIntegralSrgNat 27 16 6 20 4 2 = true := by decide
