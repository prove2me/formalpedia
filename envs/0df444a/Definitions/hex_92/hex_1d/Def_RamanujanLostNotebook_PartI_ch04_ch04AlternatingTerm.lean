-- Prove2me | Definitions.hex_92.hex_1d.Def_RamanujanLostNotebook_PartI_ch04_ch04AlternatingTerm
-- name    : RamanujanLostNotebook_PartI_ch04_ch04AlternatingTerm
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-10-11T11:55:28.837978+00:00
-- url     : https://prove2.me/theorems/921d1ce3-e671-4b8c-8127-6b4898e78ddc
-- title:
--   Ramanujan's Lost Notebook Part I, Ch. 4: ch04AlternatingTerm
-- statement:
--   One alternating quadratic monomial, (-1)^n q^((A n²+B n+D)/2).
--   Each call in this chapter has an even, nonnegative numerator on its actual index set,
--   so integer division and toNat preserve the printed exponent exactly.
--   The sign uses integer powers, including negative n. No convergence is assumed here.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 4.

import Mathlib

noncomputable section

namespace RamanujanLostNotebook.PartI

/-- One alternating quadratic monomial, (-1)^n q^((A n²+B n+D)/2).
Each call in this chapter has an even, nonnegative numerator on its actual index set,
so integer division and toNat preserve the printed exponent exactly.
The sign uses integer powers, including negative n. No convergence is assumed here. -/
def ch04AlternatingTerm (A B D : ℤ) (q : ℂ) (n : ℤ) : ℂ :=
  (-1 : ℂ) ^ n * q ^ ((A * n ^ 2 + B * n + D) / 2).toNat

end RamanujanLostNotebook.PartI

end


