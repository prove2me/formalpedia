-- Prove2me | Definitions.hex_ea.hex_c5.Def_RamanujanLostNotebook_PartI_ch15_ch15G
-- name    : RamanujanLostNotebook_PartI_ch15_ch15G
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-10-11T09:20:36.373141+00:00
-- url     : https://prove2.me/theorems/eac5e04e-ae71-4080-868d-ec02c48a5898
-- title:
--   Ramanujan's Lost Notebook Part I, Ch. 15: ch15G
-- statement:
--   G(q)=2√λ(q)(U(q)^5+1/U(q)^5), (15.6.5), p.343. This is the chapter-specific G, unrelated to the Rogers–Ramanujan series rrG.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 15.

import Mathlib
import Definitions.hex_04.hex_23.Def_RamanujanLostNotebook_PartI_ch15_ch15Lambda
import Definitions.hex_6d.hex_e7.Def_RamanujanLostNotebook_PartI_ch15_ch15U

noncomputable section

namespace RamanujanLostNotebook.PartI

/-- G(q)=2√λ(q)(U(q)^5+1/U(q)^5), (15.6.5), p.343. This is the chapter-specific G, unrelated to the Rogers–Ramanujan series rrG. -/
def ch15G (q : ℝ) : ℝ :=
  2 * Real.sqrt (ch15Lambda q) * (ch15U q ^ 5 + 1 / ch15U q ^ 5)

end RamanujanLostNotebook.PartI

end


