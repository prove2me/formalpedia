-- Prove2me | Definitions.hex_07.hex_ac.Def_RamanujanLostNotebook_PartI_ch18_ch18TriangleCount
-- name    : RamanujanLostNotebook_PartI_ch18_ch18TriangleCount
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-10-11T08:33:27.129235+00:00
-- url     : https://prove2.me/theorems/07acf9eb-b80b-44d3-ac08-903bb57bf505
-- title:
--   Ramanujan's Lost Notebook Part I, Ch. 18: ch18TriangleCount
-- statement:
--   Ordered representations of n by k triangular numbers j(j+1)/2 with
--   j≥0 (printed p.395). The coefficient of X^n is exact using j=0,...,n;
--   terms with larger j have degree greater than n. The zero count is one.
--   No signs or negative indices are included in this triangular convention.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 18.

import Mathlib

noncomputable section

namespace RamanujanLostNotebook.PartI

/-- Ordered representations of n by k triangular numbers j(j+1)/2 with
j≥0 (printed p.395). The coefficient of X^n is exact using j=0,...,n;
terms with larger j have degree greater than n. The zero count is one.
No signs or negative indices are included in this triangular convention. -/
noncomputable def ch18TriangleCount (k n : ℕ) : ℤ :=
  ((∑ j ∈ Finset.range (n + 1),
    (Polynomial.X : Polynomial ℤ) ^ (j * (j + 1) / 2)) ^ k).coeff n

end RamanujanLostNotebook.PartI

end


