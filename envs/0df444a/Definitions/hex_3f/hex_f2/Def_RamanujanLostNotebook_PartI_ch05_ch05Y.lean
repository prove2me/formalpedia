-- Prove2me | Definitions.hex_3f.hex_f2.Def_RamanujanLostNotebook_PartI_ch05_ch05Y
-- name    : RamanujanLostNotebook_PartI_ch05_ch05Y
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-10-11T07:01:43.390985+00:00
-- url     : https://prove2.me/theorems/3ff2f863-c686-4c51-9e46-2285e236b87c
-- title:
--   Ramanujan's Lost Notebook Part I, Ch. 5: ch05Y
-- statement:
--   Y=Aₙ(a)+λAₙ₋₂(aq), (5.3.7), p.136. The square root of its discriminant is continued from 1 along simultaneous scaling of a and λ; a principal complex square root is not interchangeable with that branch.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 5.

import Mathlib
import Definitions.hex_dc.hex_54.Def_RamanujanLostNotebook_PartI_ch05_ch05AInt

noncomputable section

namespace RamanujanLostNotebook.PartI

/-- Y=Aₙ(a)+λAₙ₋₂(aq), (5.3.7), p.136. The square root of its discriminant is continued from 1 along simultaneous scaling of a and λ; a principal complex square root is not interchangeable with that branch. -/
def ch05Y (n : ℕ) (a q lam : ℂ) : ℂ :=
  ch05AInt a q (n : ℤ) + lam * ch05AInt (a * q) q ((n : ℤ) - 2)

end RamanujanLostNotebook.PartI

end


