-- Prove2me | Definitions.hex_95.hex_af.Def_RamanujanLostNotebook_PartI_ch13_ch13RamY2
-- name    : RamanujanLostNotebook_PartI_ch13_ch13RamY2
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-10-11T10:25:57.567624+00:00
-- url     : https://prove2.me/theorems/95af45d2-a7d7-4118-9cbc-f05ecdedbe96
-- title:
--   Ramanujan's Lost Notebook Part I, Ch. 13: ch13RamY2
-- statement:
--   y_2(N), exactly the product of the two tails in (13.1.9).
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 13.

import Mathlib
import Definitions.hex_d8.hex_51.Def_RamanujanLostNotebook_PartI_ch13_ch13S

noncomputable section

namespace RamanujanLostNotebook.PartI

/-- y_2(N), exactly the product of the two tails in (13.1.9). -/
def ch13RamY2 (q : ℂ) (N : ℕ) : ℂ :=
  (∑' j : ℕ, (-1 : ℂ) ^ (j + N) * ((j + N + 1 : ℕ) : ℂ) *
    q ^ ((j + N) * (j + N + 1))) *
  (∑' j : ℕ, (-1 : ℂ) ^ (j + N) * q ^ ((j + N) * (j + N + 1))) / ch13S q ^ 2

end RamanujanLostNotebook.PartI

end


