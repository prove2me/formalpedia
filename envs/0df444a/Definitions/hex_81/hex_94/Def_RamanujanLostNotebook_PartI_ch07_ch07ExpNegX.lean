-- Prove2me | Definitions.hex_81.hex_94.Def_RamanujanLostNotebook_PartI_ch07_ch07ExpNegX
-- name    : RamanujanLostNotebook_PartI_ch07_ch07ExpNegX
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-10-11T04:53:40.814866+00:00
-- url     : https://prove2.me/theorems/81941e25-601f-4f10-8c64-d247564b0746
-- title:
--   Ramanujan's Lost Notebook Part I, Ch. 7: ch07ExpNegX
-- statement:
--   The formal power series exp(−X) = ∑ (−1)ⁿXⁿ/n! over the rational function field ℚ(t); it plays the role of q = e^{−X} in the formal factor statements.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 7.

import Mathlib

noncomputable section

namespace RamanujanLostNotebook.PartI

/-- The formal power series exp(−X) = ∑ (−1)ⁿXⁿ/n! over the rational function field ℚ(t); it plays the role of q = e^{−X} in the formal factor statements. -/
noncomputable def ch07ExpNegX : PowerSeries (RatFunc ℚ) :=
  PowerSeries.mk fun n : ℕ => (-1 : RatFunc ℚ) ^ n / (n.factorial : RatFunc ℚ)

end RamanujanLostNotebook.PartI

end


