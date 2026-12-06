-- Prove2me | Definitions.hex_24.hex_de.Def_RamanujanLostNotebook_PartI_ch05_ch05A
-- name    : RamanujanLostNotebook_PartI_ch05_ch05A
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-10-11T06:54:57.088732+00:00
-- url     : https://prove2.me/theorems/24ded47f-83fe-492f-8af5-ef923c75c10a
-- title:
--   Ramanujan's Lost Notebook Part I, Ch. 5: ch05A
-- statement:
--   Aₙ(a), the finite Gaussian sum in Entry 5.3.1, p.134. The summation stops at floor((n+1)/2); n−j+1 is nonnegative throughout that range. A₀=1.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 5.

import Mathlib
import Definitions.hex_e1.hex_a6.Def_RamanujanLostNotebook_PartI_ch05_ch05Gaussian

noncomputable section

namespace RamanujanLostNotebook.PartI

/-- Aₙ(a), the finite Gaussian sum in Entry 5.3.1, p.134. The summation stops at floor((n+1)/2); n−j+1 is nonnegative throughout that range. A₀=1. -/
def ch05A (a q : ℂ) (n : ℕ) : ℂ :=
  ∑ j ∈ Finset.range ((n + 1) / 2 + 1),
    a ^ j * q ^ (j ^ 2) * ch05Gaussian q (n - j + 1) j

end RamanujanLostNotebook.PartI

end


