-- Prove2me | Definitions.hex_5a.hex_f7.Def_RamanujanLostNotebook_PartI_ch04_ch04ProductTrunc
-- name    : RamanujanLostNotebook_PartI_ch04_ch04ProductTrunc
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-10-11T11:55:45.18967+00:00
-- url     : https://prove2.me/theorems/5af76574-339a-417c-a524-a366b7c72d46
-- title:
--   Ramanujan's Lost Notebook Part I, Ch. 4: ch04ProductTrunc
-- statement:
--   Polynomial truncation of C (swap=false) or 1/C (swap=true), printed pp.107–108.
--   Numerator factors have residues 2,3 modulo 5 for C and 1,4 for 1/C.
--   Every reciprocal factor is replaced by its finite geometric series through j=N.
--   Factors of degree>N and geometric tails have no effect through degree N.
--   This is an exact coefficient construction, not an analytic truncation theorem.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 4.

import Mathlib

noncomputable section

namespace RamanujanLostNotebook.PartI

/-- Polynomial truncation of C (swap=false) or 1/C (swap=true), printed pp.107–108.
Numerator factors have residues 2,3 modulo 5 for C and 1,4 for 1/C.
Every reciprocal factor is replaced by its finite geometric series through j=N.
Factors of degree>N and geometric tails have no effect through degree N.
This is an exact coefficient construction, not an analytic truncation theorem. -/
def ch04ProductTrunc (swap : Bool) (N : ℕ) : Polynomial ℤ :=
  ∏ k ∈ Finset.Icc 1 N,
    if k % 5 = 0 then 1 else
      if (if swap then k % 5 = 1 ∨ k % 5 = 4 else k % 5 = 2 ∨ k % 5 = 3) then
        1 - (Polynomial.X : Polynomial ℤ) ^ k
      else ∑ j ∈ Finset.range (N + 1), (Polynomial.X : Polynomial ℤ) ^ (k * j)

end RamanujanLostNotebook.PartI

end


