-- Prove2me | Definitions.hex_06.hex_ab.Def_RamanujanLostNotebook_PartI_ch15_ch15P15
-- name    : RamanujanLostNotebook_PartI_ch15_ch15P15
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-10-11T09:16:15.773354+00:00
-- url     : https://prove2.me/theorems/06ab3641-44ee-45c2-8872-2e9efd913a31
-- title:
--   Ramanujan's Lost Notebook Part I, Ch. 15: ch15P15
-- statement:
--   P(q) of Lemma 15.7.2, p.349. The defining products converge and their denominator factors are nonzero for 0<q<1; definitions outside that domain are not source values.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 15.

import Mathlib
import Definitions.hex_41.hex_d6.Def_RamanujanLostNotebook_PartI_ch15_ch15F

noncomputable section

namespace RamanujanLostNotebook.PartI

/-- P(q) of Lemma 15.7.2, p.349. The defining products converge and their denominator factors are nonzero for 0<q<1; definitions outside that domain are not source values. -/
def ch15P15 (q : ℝ) : ℝ :=
  (ch15F q / ch15F (q ^ 5)) ^ 6 / q

end RamanujanLostNotebook.PartI

end


