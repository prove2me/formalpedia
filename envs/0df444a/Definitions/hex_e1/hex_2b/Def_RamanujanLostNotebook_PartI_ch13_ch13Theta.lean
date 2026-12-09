-- Prove2me | Definitions.hex_e1.hex_2b.Def_RamanujanLostNotebook_PartI_ch13_ch13Theta
-- name    : RamanujanLostNotebook_PartI_ch13_ch13Theta
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-10-11T10:23:06.760602+00:00
-- url     : https://prove2.me/theorems/e12bff11-20b9-40e3-ba55-0eb209c11bcd
-- title:
--   Ramanujan's Lost Notebook Part I, Ch. 13: ch13Theta
-- statement:
--   Laurent theta theta_(m,k), (13.4.1). Negative q-exponents require q!=0.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 13.

import Mathlib
import Definitions.hex_cb.hex_38.Def_RamanujanLostNotebook_PartI_ch13_ch13Falling

noncomputable section

namespace RamanujanLostNotebook.PartI

/-- Laurent theta theta_(m,k), (13.4.1). Negative q-exponents require q!=0. -/
def ch13Theta (m : ℤ) (k : ℕ) (q : ℂ) : ℂ :=
  ∑' n : ℤ, (-1 : ℂ) ^ n * ch13Falling n k * q ^ (n * n + m * n)

end RamanujanLostNotebook.PartI

end


