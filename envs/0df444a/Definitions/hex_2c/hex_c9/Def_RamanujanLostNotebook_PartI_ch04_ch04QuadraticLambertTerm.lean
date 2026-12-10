-- Prove2me | Definitions.hex_2c.hex_c9.Def_RamanujanLostNotebook_PartI_ch04_ch04QuadraticLambertTerm
-- name    : RamanujanLostNotebook_PartI_ch04_ch04QuadraticLambertTerm
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-10-11T11:55:34.214403+00:00
-- url     : https://prove2.me/theorems/2cc9e4b1-8d31-4c02-8639-2073eb200586
-- title:
--   Ramanujan's Lost Notebook Part I, Ch. 4: ch04QuadraticLambertTerm
-- statement:
--   The summand q^(5 n²+2 j n)(1+q^(5 n+j))/(1−q^(5 n+j)), (4.4.3).
--   Use n≥0 and j>0 for the unilateral lemma (q=0 is allowed).
--   The bilateral entry uses j=1,2 and q≠0. Integer powers retain the negative-index terms.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 4.

import Mathlib

noncomputable section

namespace RamanujanLostNotebook.PartI

/-- The summand q^(5 n²+2 j n)(1+q^(5 n+j))/(1−q^(5 n+j)), (4.4.3).
Use n≥0 and j>0 for the unilateral lemma (q=0 is allowed).
The bilateral entry uses j=1,2 and q≠0. Integer powers retain the negative-index terms. -/
def ch04QuadraticLambertTerm (j : ℕ) (q : ℂ) (n : ℤ) : ℂ :=
  q ^ (5 * n ^ 2 + 2 * (j : ℤ) * n) *
    (1 + q ^ (5 * n + (j : ℤ))) / (1 - q ^ (5 * n + (j : ℤ)))

end RamanujanLostNotebook.PartI

end


