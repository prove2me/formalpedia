-- Prove2me | Definitions.hex_52.hex_ed.Def_RamanujanLostNotebook_PartI_ch18_ch18Theta7
-- name    : RamanujanLostNotebook_PartI_ch18_ch18Theta7
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-10-11T08:33:17.130432+00:00
-- url     : https://prove2.me/theorems/52ed1526-d207-4748-a980-027c169eb925
-- title:
--   Ramanujan's Lost Notebook Part I, Ch. 18: ch18Theta7
-- statement:
--   The series T(q), printed p.404, for the quadratic form m²+mn+2n².
--   Pairs are ordered and signed. The series is used only for ‖q‖<1.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 18.

import Mathlib

noncomputable section

namespace RamanujanLostNotebook.PartI

/-- The series T(q), printed p.404, for the quadratic form m²+mn+2n².
Pairs are ordered and signed. The series is used only for ‖q‖<1. -/
noncomputable def ch18Theta7 (q : ℂ) : ℂ :=
  ∑' v : ℤ × ℤ, q ^ (v.1 ^ 2 + v.1 * v.2 + 2 * v.2 ^ 2).toNat

end RamanujanLostNotebook.PartI

end


