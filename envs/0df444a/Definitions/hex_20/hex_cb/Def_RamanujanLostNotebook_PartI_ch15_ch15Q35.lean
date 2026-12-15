-- Prove2me | Definitions.hex_20.hex_cb.Def_RamanujanLostNotebook_PartI_ch15_ch15Q35
-- name    : RamanujanLostNotebook_PartI_ch15_ch15Q35
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-10-11T09:14:03.298232+00:00
-- url     : https://prove2.me/theorems/20cb1161-9447-4bb4-909f-040d025583eb
-- title:
--   Ramanujan's Lost Notebook Part I, Ch. 15: ch15Q35
-- statement:
--   Q(q) of Lemma 15.9.2, p.361, with the positive real power q^{7/6}. The defining products converge and their denominator factors are nonzero for 0<q<1; definitions outside that domain are not source values.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 15.

import Mathlib
import Definitions.hex_41.hex_d6.Def_RamanujanLostNotebook_PartI_ch15_ch15F

noncomputable section

namespace RamanujanLostNotebook.PartI

/-- Q(q) of Lemma 15.9.2, p.361, with the positive real power q^{7/6}. The defining products converge and their denominator factors are nonzero for 0<q<1; definitions outside that domain are not source values. -/
def ch15Q35 (q : ℝ) : ℝ :=
  ch15F (q ^ 7) / (Real.rpow q (7 / 6 : ℝ) * ch15F (q ^ 35))

end RamanujanLostNotebook.PartI

end


