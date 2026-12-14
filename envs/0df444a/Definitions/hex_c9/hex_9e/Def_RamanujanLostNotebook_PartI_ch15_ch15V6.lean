-- Prove2me | Definitions.hex_c9.hex_9e.Def_RamanujanLostNotebook_PartI_ch15_ch15V6
-- name    : RamanujanLostNotebook_PartI_ch15_ch15V6
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-10-11T09:14:09.001968+00:00
-- url     : https://prove2.me/theorems/c99ecbde-bf8b-405b-98f7-f569309c2820
-- title:
--   Ramanujan's Lost Notebook Part I, Ch. 15: ch15V6
-- statement:
--   v(q) of (15.10.1), p.365. The defining products converge and their denominator factors are nonzero for 0<q<1; definitions outside that domain are not source values.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 15.

import Mathlib
import Definitions.hex_41.hex_d6.Def_RamanujanLostNotebook_PartI_ch15_ch15F

noncomputable section

namespace RamanujanLostNotebook.PartI

/-- v(q) of (15.10.1), p.365. The defining products converge and their denominator factors are nonzero for 0<q<1; definitions outside that domain are not source values. -/
def ch15V6 (q : ℝ) : ℝ :=
  q * (ch15F (q ^ 2) * ch15F (q ^ 6) / (ch15F q * ch15F (q ^ 3))) ^ 6

end RamanujanLostNotebook.PartI

end


