-- Prove2me | Definitions.hex_65.hex_dc.Def_RamanujanLostNotebook_PartI_ch13_ch13Partial
-- name    : RamanujanLostNotebook_PartI_ch13_ch13Partial
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-10-11T10:22:24.187135+00:00
-- url     : https://prove2.me/theorems/65dcb5bb-4d79-440a-a06e-9e82bea5f0c1
-- title:
--   Ramanujan's Lost Notebook Part I, Ch. 13: ch13Partial
-- statement:
--   Partial theta p_infinity(a), (13.11.1), convergent for every a when |q|<1.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 13.

import Mathlib

noncomputable section

namespace RamanujanLostNotebook.PartI

/-- Partial theta p_infinity(a), (13.11.1), convergent for every a when |q|<1. -/
def ch13Partial (q a : ℂ) : ℂ :=
  ∑' j : ℕ, a ^ j * q ^ (j * j)

end RamanujanLostNotebook.PartI

end


