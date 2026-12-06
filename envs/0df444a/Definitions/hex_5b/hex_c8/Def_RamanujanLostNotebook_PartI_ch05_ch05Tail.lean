-- Prove2me | Definitions.hex_5b.hex_c8.Def_RamanujanLostNotebook_PartI_ch05_ch05Tail
-- name    : RamanujanLostNotebook_PartI_ch05_ch05Tail
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-10-11T06:51:20.68676+00:00
-- url     : https://prove2.me/theorems/5bc85f02-9252-4b12-b5e5-c64712892d2b
-- title:
--   Ramanujan's Lost Notebook Part I, Ch. 5: ch05Tail
-- statement:
--   The finite fraction in Entry 5.3.1(iv): 1/(1+aq/(1+aq²/(...+aqⁿ/(1+η)))). The n=0 case is 1/(1+η). Numerical use requires the definedness predicate stated next (its domain condition).
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 5.

import Mathlib

noncomputable section

namespace RamanujanLostNotebook.PartI

/-- The finite fraction in Entry 5.3.1(iv): 1/(1+aq/(1+aq²/(...+aqⁿ/(1+η)))). The n=0 case is 1/(1+η). Numerical use requires the definedness predicate stated next (its domain condition). -/
def ch05Tail (q eta : ℂ) : ℕ → ℂ → ℂ
  | 0, _ => 1 / (1 + eta)
  | n + 1, a => 1 / (1 + a * q * ch05Tail q eta n (a * q))

end RamanujanLostNotebook.PartI

end


