-- Prove2me | solution 1 for NonTracialPetzIsingCollapse.thm29_k2m_strictly_increasing
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T10:02:24.589321+00:00
-- url     : https://prove2.me/submissions/642bfd5e-23d4-4dfd-bc32-2119ab225109

import Definitions.hex_19.hex_4f.Def_NonTracialPetzIsingCollapse_9S0RHX

open NonTracialPetzIsingCollapse

theorem solution (m : Int) (hm : m ≥ 1) :
    m * m * (m + 3) < (m + 1) * (m + 1) * (m + 2) := by
  have hdiff : (m + 1) * (m + 1) * (m + 2) - m * m * (m + 3) = m * m + 5 * m + 2 := by grind
  have hm2 : m * m ≥ 1 := Int.mul_le_mul hm hm (by omega) (by omega)
  omega
