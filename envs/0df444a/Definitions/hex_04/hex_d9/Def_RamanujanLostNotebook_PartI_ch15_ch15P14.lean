-- Prove2me | Definitions.hex_04.hex_d9.Def_RamanujanLostNotebook_PartI_ch15_ch15P14
-- name    : RamanujanLostNotebook_PartI_ch15_ch15P14
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-10-11T09:13:51.472556+00:00
-- url     : https://prove2.me/theorems/04d95fa2-476d-4fc6-ab0f-cd7ef4a73804
-- title:
--   Ramanujan's Lost Notebook Part I, Ch. 15: ch15P14
-- statement:
--   P(q) of (15.8.4), p.357. The defining products converge and their denominator factors are nonzero for 0<q<1; definitions outside that domain are not source values.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 15.

import Mathlib
import Definitions.hex_41.hex_d6.Def_RamanujanLostNotebook_PartI_ch15_ch15F

noncomputable section

namespace RamanujanLostNotebook.PartI

/-- P(q) of (15.8.4), p.357. The defining products converge and their denominator factors are nonzero for 0<q<1; definitions outside that domain are not source values. -/
def ch15P14 (q : ℝ) : ℝ :=
  (ch15F q / ch15F (q ^ 7)) ^ 4 / q

end RamanujanLostNotebook.PartI

end


