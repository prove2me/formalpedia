-- Prove2me | Definitions.hex_bd.hex_d3.Def_RamanujanLostNotebook_PartI_ch18_ch18Legendre
-- name    : RamanujanLostNotebook_PartI_ch18_ch18Legendre
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-10-11T08:33:12.840983+00:00
-- url     : https://prove2.me/theorems/bdd34a16-c716-44b3-84e3-518bc83da31e
-- title:
--   Ramanujan's Lost Notebook Part I, Ch. 18: ch18Legendre
-- statement:
--   The Legendre symbol (n/p) for the primes p=3,5,7 used in this chapter.
--   It is zero on multiples of p, one on nonzero square residues, and minus one
--   on the other residues. This finite definition makes no convention for
--   composite moduli relevant to any theorem here.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 18.

import Mathlib

noncomputable section

namespace RamanujanLostNotebook.PartI

/-- The Legendre symbol (n/p) for the primes p=3,5,7 used in this chapter.
It is zero on multiples of p, one on nonzero square residues, and minus one
on the other residues. This finite definition makes no convention for
composite moduli relevant to any theorem here. -/
noncomputable def ch18Legendre (p n : ℕ) : ℤ := by
  classical
  exact if n % p = 0 then 0 else
    if ∃ k ∈ Finset.range p, k ^ 2 % p = n % p then 1 else -1

end RamanujanLostNotebook.PartI

end


