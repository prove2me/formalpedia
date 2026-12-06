-- Prove2me | Definitions.hex_53.hex_7c.Def_RamanujanLostNotebook_PartI_ch13_ch13RamY1
-- name    : RamanujanLostNotebook_PartI_ch13_ch13RamY1
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-10-11T10:26:02.38533+00:00
-- url     : https://prove2.me/theorems/537c6f5a-f4ef-4804-a7d8-a8c69d672014
-- title:
--   Ramanujan's Lost Notebook Part I, Ch. 13: ch13RamY1
-- statement:
--   y_1(N), exactly the tail ratio (13.1.8); index N>=1.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 13.

import Mathlib
import Definitions.hex_d8.hex_51.Def_RamanujanLostNotebook_PartI_ch13_ch13S

noncomputable section

namespace RamanujanLostNotebook.PartI

/-- y_1(N), exactly the tail ratio (13.1.8); index N>=1. -/
def ch13RamY1 (q : ℂ) (N : ℕ) : ℂ :=
  (∑' j : ℕ, (-1 : ℂ) ^ (j + N) * q ^ ((j + N) * (j + N + 1))) / ch13S q

end RamanujanLostNotebook.PartI

end


