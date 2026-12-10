-- Prove2me | Definitions.hex_4c.hex_05.Def_RamanujanLostNotebook_PartI_ch15_ch15R15
-- name    : RamanujanLostNotebook_PartI_ch15_ch15R15
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-10-11T09:14:22.671359+00:00
-- url     : https://prove2.me/theorems/4c056dec-03c5-4f9e-aec7-910e102c2e6c
-- title:
--   Ramanujan's Lost Notebook Part I, Ch. 15: ch15R15
-- statement:
--   R(q) of Lemma 15.7.1, p.349. The defining products converge and their denominator factors are nonzero for 0<q<1; definitions outside that domain are not source values.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 15.

import Mathlib
import Definitions.hex_41.hex_d6.Def_RamanujanLostNotebook_PartI_ch15_ch15F

noncomputable section

namespace RamanujanLostNotebook.PartI

/-- R(q) of Lemma 15.7.1, p.349. The defining products converge and their denominator factors are nonzero for 0<q<1; definitions outside that domain are not source values. -/
def ch15R15 (q : ℝ) : ℝ :=
  (ch15F q * ch15F (q ^ 5) / (ch15F (q ^ 3) * ch15F (q ^ 15))) ^ 2 / q

end RamanujanLostNotebook.PartI

end


