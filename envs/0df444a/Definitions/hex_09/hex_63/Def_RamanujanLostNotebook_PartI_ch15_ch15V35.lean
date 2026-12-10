-- Prove2me | Definitions.hex_09.hex_63.Def_RamanujanLostNotebook_PartI_ch15_ch15V35
-- name    : RamanujanLostNotebook_PartI_ch15_ch15V35
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-10-11T09:16:38.634994+00:00
-- url     : https://prove2.me/theorems/0963a8a8-daa1-41e0-8fc7-66bb46dd7668
-- title:
--   Ramanujan's Lost Notebook Part I, Ch. 15: ch15V35
-- statement:
--   v(q) of (15.9.1), p.361. The editors replace the squared manuscript parameter by this parameter. The defining products converge and their denominator factors are nonzero for 0<q<1; definitions outside that domain are not source values.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 15.

import Mathlib
import Definitions.hex_41.hex_d6.Def_RamanujanLostNotebook_PartI_ch15_ch15F

noncomputable section

namespace RamanujanLostNotebook.PartI

/-- v(q) of (15.9.1), p.361. The editors replace the squared manuscript parameter by this parameter. The defining products converge and their denominator factors are nonzero for 0<q<1; definitions outside that domain are not source values. -/
def ch15V35 (q : ℝ) : ℝ :=
  q * ch15F q * ch15F (q ^ 35) / (ch15F (q ^ 5) * ch15F (q ^ 7))

end RamanujanLostNotebook.PartI

end


