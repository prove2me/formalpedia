-- Prove2me | Definitions.hex_d8.hex_51.Def_RamanujanLostNotebook_PartI_ch13_ch13S
-- name    : RamanujanLostNotebook_PartI_ch13_ch13S
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-10-11T10:22:42.288541+00:00
-- url     : https://prove2.me/theorems/d8515b74-dc9d-4ba6-b42b-30e4e0742ba4
-- title:
--   Ramanujan's Lost Notebook Part I, Ch. 13: ch13S
-- statement:
--   The Jacobi odd theta series occurring in (13.1.8) and Theorem 13.10.1.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 13.

import Mathlib

noncomputable section

namespace RamanujanLostNotebook.PartI

/-- The Jacobi odd theta series occurring in (13.1.8) and Theorem 13.10.1. -/
def ch13S (q : ℂ) : ℂ :=
  ∑' j : ℕ, (-1 : ℂ) ^ j * (2 * (j : ℂ) + 1) * q ^ (j * j + j)

end RamanujanLostNotebook.PartI

end


