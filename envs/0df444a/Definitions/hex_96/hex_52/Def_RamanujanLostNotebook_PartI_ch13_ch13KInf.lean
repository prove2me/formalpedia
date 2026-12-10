-- Prove2me | Definitions.hex_96.hex_52.Def_RamanujanLostNotebook_PartI_ch13_ch13KInf
-- name    : RamanujanLostNotebook_PartI_ch13_ch13KInf
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-10-11T10:22:52.522722+00:00
-- url     : https://prove2.me/theorems/9652bdd6-86f0-4f5d-8ef5-84c6942a4a47
-- title:
--   Ramanujan's Lost Notebook Part I, Ch. 13: ch13KInf
-- statement:
--   K_infinity(z), (13.6.4). Its parameter is z, rather than a=qz.
--   For |q|<1 the series is absolutely convergent for every z.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 13.

import Mathlib
import Definitions.hex_07.hex_a4.Def_RamanujanLostNotebook_PartI_shared_qPoch

noncomputable section

namespace RamanujanLostNotebook.PartI

/-- K_infinity(z), (13.6.4). Its parameter is z, rather than a=qz.
For |q|<1 the series is absolutely convergent for every z. -/
def ch13KInf (q z : ℂ) : ℂ :=
  ∑' j : ℕ, q ^ (j * j + j) * z ^ j / qPoch q q j

end RamanujanLostNotebook.PartI

end


