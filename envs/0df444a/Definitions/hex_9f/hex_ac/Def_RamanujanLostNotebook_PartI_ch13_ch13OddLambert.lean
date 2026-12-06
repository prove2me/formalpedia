-- Prove2me | Definitions.hex_9f.hex_ac.Def_RamanujanLostNotebook_PartI_ch13_ch13OddLambert
-- name    : RamanujanLostNotebook_PartI_ch13_ch13OddLambert
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-10-11T10:23:16.939299+00:00
-- url     : https://prove2.me/theorems/9fac0262-6812-4e7b-a491-af6d73ea4024
-- title:
--   Ramanujan's Lost Notebook Part I, Ch. 13: ch13OddLambert
-- statement:
--   The odd Lambert series in (13.1.4).
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 13.

import Mathlib

noncomputable section

namespace RamanujanLostNotebook.PartI

/-- The odd Lambert series in (13.1.4). -/
def ch13OddLambert (q : ℂ) : ℂ :=
  ∑' n : ℕ, (2 * (n : ℂ) + 1) * q ^ (2 * n + 1) / (1 - q ^ (2 * n + 1))

end RamanujanLostNotebook.PartI

end


