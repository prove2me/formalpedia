-- Prove2me | Definitions.hex_4d.hex_84.Def_RamanujanLostNotebook_PartI_ch15_ch15P35
-- name    : RamanujanLostNotebook_PartI_ch15_ch15P35
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-10-11T09:13:48.97896+00:00
-- url     : https://prove2.me/theorems/4d842319-8593-4571-99f5-2f004b1bb876
-- title:
--   Ramanujan's Lost Notebook Part I, Ch. 15: ch15P35
-- statement:
--   P(q) of Lemma 15.9.2, p.361, with the positive real power q^{1/6}. The defining products converge and their denominator factors are nonzero for 0<q<1; definitions outside that domain are not source values.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 15.

import Mathlib
import Definitions.hex_41.hex_d6.Def_RamanujanLostNotebook_PartI_ch15_ch15F

noncomputable section

namespace RamanujanLostNotebook.PartI

/-- P(q) of Lemma 15.9.2, p.361, with the positive real power q^{1/6}. The defining products converge and their denominator factors are nonzero for 0<q<1; definitions outside that domain are not source values. -/
def ch15P35 (q : ℝ) : ℝ :=
  ch15F q / (Real.rpow q (1 / 6 : ℝ) * ch15F (q ^ 5))

end RamanujanLostNotebook.PartI

end


