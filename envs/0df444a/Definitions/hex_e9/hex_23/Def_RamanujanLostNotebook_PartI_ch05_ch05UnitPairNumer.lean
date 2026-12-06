-- Prove2me | Definitions.hex_e9.hex_23.Def_RamanujanLostNotebook_PartI_ch05_ch05UnitPairNumer
-- name    : RamanujanLostNotebook_PartI_ch05_ch05UnitPairNumer
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-10-11T06:50:58.698715+00:00
-- url     : https://prove2.me/theorems/e923abe7-f925-48a2-8b04-0d3096d81041
-- title:
--   Ramanujan's Lost Notebook Part I, Ch. 5: ch05UnitPairNumer
-- statement:
--   Partial numerators on the left of (5.5.6), p.142: 1,−1,1,−1,1,… . Partial denominators are supplied separately.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 5.

import Mathlib

noncomputable section

namespace RamanujanLostNotebook.PartI

/-- Partial numerators on the left of (5.5.6), p.142: 1,−1,1,−1,1,… . Partial denominators are supplied separately. -/
def ch05UnitPairNumer (k : ℕ) : ℂ :=
  if k ≤ 1 then 1 else if k % 2 = 0 then -1 else 1

end RamanujanLostNotebook.PartI

end


