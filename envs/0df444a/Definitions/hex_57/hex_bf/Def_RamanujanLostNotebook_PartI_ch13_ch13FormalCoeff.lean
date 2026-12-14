-- Prove2me | Definitions.hex_57.hex_bf.Def_RamanujanLostNotebook_PartI_ch13_ch13FormalCoeff
-- name    : RamanujanLostNotebook_PartI_ch13_ch13FormalCoeff
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-10-11T10:28:46.321091+00:00
-- url     : https://prove2.me/theorems/57bfef8b-47ac-4981-b0d7-d05003b02af5
-- title:
--   Ramanujan's Lost Notebook Part I, Ch. 13: ch13FormalCoeff
-- statement:
--   Scalar coefficient of the formal bilateral identity: sum the expanded coefficient
--   terms over integer n. Summability is a separate conclusion of Theorem 13.5.1.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 13.

import Mathlib
import Definitions.hex_7c.hex_7b.Def_RamanujanLostNotebook_PartI_ch13_ch13FormalTerm

noncomputable section

namespace RamanujanLostNotebook.PartI

/-- Scalar coefficient of the formal bilateral identity: sum the expanded coefficient
terms over integer n. Summability is a separate conclusion of Theorem 13.5.1. -/
def ch13FormalCoeff (q : ℂ) (y : ℕ → ℂ) (N : ℕ) : ℂ :=
  ∑' n : ℤ, ch13FormalTerm q y N n

end RamanujanLostNotebook.PartI

end


