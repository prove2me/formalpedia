-- Prove2me | Definitions.hex_55.hex_d3.Def_RamanujanLostNotebook_PartI_ch15_ch15Epsilon
-- name    : RamanujanLostNotebook_PartI_ch15_ch15Epsilon
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-10-11T09:10:45.999869+00:00
-- url     : https://prove2.me/theorems/55d3d6de-c278-4e49-a773-a4d32978404e
-- title:
--   Ramanujan's Lost Notebook Part I, Ch. 15: ch15Epsilon
-- statement:
--   ε=(√5+1)/2, the positive golden ratio used throughout Sections 15.4–15.7.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 15.

import Mathlib

noncomputable section

namespace RamanujanLostNotebook.PartI

/-- ε=(√5+1)/2, the positive golden ratio used throughout Sections 15.4–15.7. -/
def ch15Epsilon : ℝ := (Real.sqrt 5 + 1) / 2

end RamanujanLostNotebook.PartI

end


