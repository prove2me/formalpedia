-- Prove2me | Definitions.hex_79.hex_d2.Def_RamanujanLostNotebook_PartI_ch07_ch07RPrefix
-- name    : RamanujanLostNotebook_PartI_ch07_ch07RPrefix
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-10-11T04:53:52.926288+00:00
-- url     : https://prove2.me/theorems/79d28894-5069-4a36-8df3-608508f3ee26
-- title:
--   Ramanujan's Lost Notebook Part I, Ch. 7: ch07RPrefix
-- statement:
--   The first three exponent coefficients of Entry 7.4.1, (7.4.1); real fractional powers use 1+4a>0 on a>−1/4.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 7.

import Mathlib

noncomputable section

namespace RamanujanLostNotebook.PartI

/-- The first three exponent coefficients of Entry 7.4.1, (7.4.1); real fractional powers use 1+4a>0 on a>−1/4. -/
noncomputable def ch07RPrefix (a x : ℝ) : ℝ :=
  a * x / (1 + 4 * a) -
    a * (1 - a) * x ^ 2 / (2 * Real.rpow (1 + 4 * a) (5 / 2 : ℝ)) +
    a * (1 - a) * (1 - 14 * a) * x ^ 3 / (6 * (1 + 4 * a) ^ 4)

end RamanujanLostNotebook.PartI

end


