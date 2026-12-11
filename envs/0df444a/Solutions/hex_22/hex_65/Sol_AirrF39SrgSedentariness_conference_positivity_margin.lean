-- Prove2me | solution 1 for AirrF39SrgSedentariness.conference_positivity_margin
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T08:33:41.064373+00:00
-- url     : https://prove2.me/submissions/b731d0b2-d0d7-4e3f-aba5-3396bf6dacef

import Definitions.hex_37.hex_29.Def_SrgSedentarinessCore_82691G

open AirrF39SrgSedentariness

theorem solution (m : Nat) (hm : m ≥ 3) :
    m * m ≥ 2 * m + 3 := by
  have := Nat.mul_le_mul_right m hm
  omega
