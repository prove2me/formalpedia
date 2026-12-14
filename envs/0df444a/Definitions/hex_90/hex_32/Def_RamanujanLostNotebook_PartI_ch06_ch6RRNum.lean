-- Prove2me | Definitions.hex_90.hex_32.Def_RamanujanLostNotebook_PartI_ch06_ch6RRNum
-- name    : RamanujanLostNotebook_PartI_ch06_ch6RRNum
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-10-11T10:53:59.791076+00:00
-- url     : https://prove2.me/theorems/9032e2a7-91af-4c56-988b-d2dd3ec3cd29
-- title:
--   Ramanujan's Lost Notebook Part I, Ch. 6: ch6RRNum
-- statement:
--   Numerator of F(a,q), (6.6.1), p.165; a is real in the zero problem and 0<q<1. The series term uses (−a)^n q^(n²). The denominator is ch6RRDen and must be nonzero at a claimed zero of the quotient.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 6.

import Mathlib
import Definitions.hex_34.hex_a8.Def_RamanujanLostNotebook_PartI_ch06_ch6RRDen
import Definitions.hex_07.hex_a4.Def_RamanujanLostNotebook_PartI_shared_qPoch

noncomputable section

namespace RamanujanLostNotebook.PartI

/-- Numerator of F(a,q), (6.6.1), p.165; a is real in the zero problem and 0<q<1. The series term uses (−a)^n q^(n²). The denominator is ch6RRDen and must be nonzero at a claimed zero of the quotient. -/
noncomputable def ch6RRNum (a q : ℝ) : ℂ :=
  ∑' n : ℕ, (-(a : ℂ)) ^ n * (q : ℂ) ^ (n ^ 2) / qPoch (q : ℂ) (q : ℂ) n

end RamanujanLostNotebook.PartI

end


