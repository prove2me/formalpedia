-- Prove2me | Definitions.hex_04.hex_23.Def_RamanujanLostNotebook_PartI_ch15_ch15Lambda
-- name    : RamanujanLostNotebook_PartI_ch15_ch15Lambda
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-10-11T09:13:51.015037+00:00
-- url     : https://prove2.me/theorems/042355ea-ff54-4214-bda4-73ece0b338a3
-- title:
--   Ramanujan's Lost Notebook Part I, Ch. 15: ch15Lambda
-- statement:
--   λ(q)=q F(q⁵)^6/F(q)^6, (15.6.2), p.342; λ>0 for 0<q<1.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 15.

import Mathlib
import Definitions.hex_41.hex_d6.Def_RamanujanLostNotebook_PartI_ch15_ch15F

noncomputable section

namespace RamanujanLostNotebook.PartI

/-- λ(q)=q F(q⁵)^6/F(q)^6, (15.6.2), p.342; λ>0 for 0<q<1. -/
def ch15Lambda (q : ℝ) : ℝ := q * ch15F (q ^ 5) ^ 6 / ch15F q ^ 6

end RamanujanLostNotebook.PartI

end


