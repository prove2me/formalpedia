-- Prove2me | Definitions.hex_7e.hex_7c.Def_RamanujanLostNotebook_PartI_ch15_ch15Q14
-- name    : RamanujanLostNotebook_PartI_ch15_ch15Q14
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-10-11T09:14:15.294375+00:00
-- url     : https://prove2.me/theorems/7e7c67c3-a831-4f31-ab34-ecc13f819e9e
-- title:
--   Ramanujan's Lost Notebook Part I, Ch. 15: ch15Q14
-- statement:
--   Q(q) of (15.8.4), p.357. The defining products converge and their denominator factors are nonzero for 0<q<1; definitions outside that domain are not source values.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 15.

import Mathlib
import Definitions.hex_41.hex_d6.Def_RamanujanLostNotebook_PartI_ch15_ch15F

noncomputable section

namespace RamanujanLostNotebook.PartI

/-- Q(q) of (15.8.4), p.357. The defining products converge and their denominator factors are nonzero for 0<q<1; definitions outside that domain are not source values. -/
def ch15Q14 (q : ℝ) : ℝ :=
  (ch15F (q ^ 2) / ch15F (q ^ 14)) ^ 4 / q ^ 2

end RamanujanLostNotebook.PartI

end


