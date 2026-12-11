-- Prove2me | solution 2 for AirrF39SrgSedentariness.conference_positivity_margin
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T08:34:06.161621+00:00
-- url     : https://prove2.me/submissions/43e500dc-f6cc-473c-a22f-4186c5e9ec24

import Definitions.hex_37.hex_29.Def_SrgSedentarinessCore_82691G

open AirrF39SrgSedentariness

theorem solution (m : Nat) (hm : m ≥ 3) :
    m * m ≥ 2 * m + 3 := by
  have : m * m ≥ 3 * m := Nat.mul_le_mul_right m hm
  omega
