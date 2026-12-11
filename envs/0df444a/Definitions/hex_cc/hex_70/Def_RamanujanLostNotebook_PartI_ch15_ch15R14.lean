-- Prove2me | Definitions.hex_cc.hex_70.Def_RamanujanLostNotebook_PartI_ch15_ch15R14
-- name    : RamanujanLostNotebook_PartI_ch15_ch15R14
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-10-11T09:13:55.241898+00:00
-- url     : https://prove2.me/theorems/cc700b6f-4207-4655-88e7-f610bbdee65d
-- title:
--   Ramanujan's Lost Notebook Part I, Ch. 15: ch15R14
-- statement:
--   R(q) of (15.8.2), p.356. The defining products converge and their denominator factors are nonzero for 0<q<1; definitions outside that domain are not source values.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 15.

import Mathlib
import Definitions.hex_41.hex_d6.Def_RamanujanLostNotebook_PartI_ch15_ch15F

noncomputable section

namespace RamanujanLostNotebook.PartI

/-- R(q) of (15.8.2), p.356. The defining products converge and their denominator factors are nonzero for 0<q<1; definitions outside that domain are not source values. -/
def ch15R14 (q : ℝ) : ℝ :=
  (ch15F q * ch15F (q ^ 7) / (ch15F (q ^ 2) * ch15F (q ^ 14))) ^ 3 / q

end RamanujanLostNotebook.PartI

end


