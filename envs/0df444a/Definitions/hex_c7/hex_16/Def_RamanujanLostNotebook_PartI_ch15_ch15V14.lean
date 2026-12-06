-- Prove2me | Definitions.hex_c7.hex_16.Def_RamanujanLostNotebook_PartI_ch15_ch15V14
-- name    : RamanujanLostNotebook_PartI_ch15_ch15V14
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-10-11T09:14:00.616997+00:00
-- url     : https://prove2.me/theorems/c7166efb-ca5d-4633-be08-bdbb1921c0a3
-- title:
--   Ramanujan's Lost Notebook Part I, Ch. 15: ch15V14
-- statement:
--   v(q) of (15.8.1), p.356. The defining products converge and their denominator factors are nonzero for 0<q<1; definitions outside that domain are not source values.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 15.

import Mathlib
import Definitions.hex_41.hex_d6.Def_RamanujanLostNotebook_PartI_ch15_ch15F

noncomputable section

namespace RamanujanLostNotebook.PartI

/-- v(q) of (15.8.1), p.356. The defining products converge and their denominator factors are nonzero for 0<q<1; definitions outside that domain are not source values. -/
def ch15V14 (q : ℝ) : ℝ :=
  q * (ch15F q * ch15F (q ^ 14) / (ch15F (q ^ 2) * ch15F (q ^ 7))) ^ 4

end RamanujanLostNotebook.PartI

end


