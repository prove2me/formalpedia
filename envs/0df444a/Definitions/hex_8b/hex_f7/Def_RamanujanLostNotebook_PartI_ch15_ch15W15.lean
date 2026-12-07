-- Prove2me | Definitions.hex_8b.hex_f7.Def_RamanujanLostNotebook_PartI_ch15_ch15W15
-- name    : RamanujanLostNotebook_PartI_ch15_ch15W15
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-10-11T09:14:16.409665+00:00
-- url     : https://prove2.me/theorems/8bf7d675-7bc5-4340-af43-2658685f5121
-- title:
--   Ramanujan's Lost Notebook Part I, Ch. 15: ch15W15
-- statement:
--   v(q) in (15.7.30), p.356; W distinguishes it from (15.7.1). The defining products converge and their denominator factors are nonzero for 0<q<1; definitions outside that domain are not source values.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 15.

import Mathlib
import Definitions.hex_41.hex_d6.Def_RamanujanLostNotebook_PartI_ch15_ch15F

noncomputable section

namespace RamanujanLostNotebook.PartI

/-- v(q) in (15.7.30), p.356; W distinguishes it from (15.7.1). The defining products converge and their denominator factors are nonzero for 0<q<1; definitions outside that domain are not source values. -/
def ch15W15 (q : ℝ) : ℝ :=
  q * (ch15F (q ^ 3) * ch15F (q ^ 15) / (ch15F q * ch15F (q ^ 5))) ^ 2

end RamanujanLostNotebook.PartI

end


