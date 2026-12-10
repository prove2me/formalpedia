-- Prove2me | Definitions.hex_36.hex_ab.Def_RamanujanLostNotebook_PartI_ch13_ch13K
-- name    : RamanujanLostNotebook_PartI_ch13_ch13K
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-10-11T10:25:50.334825+00:00
-- url     : https://prove2.me/theorems/36ab3349-c19e-4d3b-a1fc-716169e31617
-- title:
--   Ramanujan's Lost Notebook Part I, Ch. 13: ch13K
-- statement:
--   K_n(z) of (13.2.1), with exponent j(j+1).
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 13.

import Mathlib
import Definitions.hex_88.hex_a9.Def_RamanujanLostNotebook_PartI_ch13_ch13Gaussian

noncomputable section

namespace RamanujanLostNotebook.PartI

/-- K_n(z) of (13.2.1), with exponent j(j+1). -/
def ch13K (q : ℂ) (n : ℕ) (z : ℂ) : ℂ :=
  ∑ j ∈ Finset.range (n + 1), ch13Gaussian q n j * q ^ (j * j + j) * z ^ j

end RamanujanLostNotebook.PartI

end


