-- Prove2me | Definitions.hex_af.hex_70.Def_RamanujanLostNotebook_PartI_ch15_ch15Q15
-- name    : RamanujanLostNotebook_PartI_ch15_ch15Q15
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-10-11T09:14:15.957329+00:00
-- url     : https://prove2.me/theorems/af701065-6cfb-470b-88e7-02e61ea4f41f
-- title:
--   Ramanujan's Lost Notebook Part I, Ch. 15: ch15Q15
-- statement:
--   Q(q) of Lemma 15.7.2, p.349, unrelated to the Eisenstein Q. The defining products converge and their denominator factors are nonzero for 0<q<1; definitions outside that domain are not source values.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 15.

import Mathlib
import Definitions.hex_41.hex_d6.Def_RamanujanLostNotebook_PartI_ch15_ch15F

noncomputable section

namespace RamanujanLostNotebook.PartI

/-- Q(q) of Lemma 15.7.2, p.349, unrelated to the Eisenstein Q. The defining products converge and their denominator factors are nonzero for 0<q<1; definitions outside that domain are not source values. -/
def ch15Q15 (q : ℝ) : ℝ :=
  (ch15F (q ^ 3) / ch15F (q ^ 15)) ^ 6 / q ^ 3

end RamanujanLostNotebook.PartI

end


