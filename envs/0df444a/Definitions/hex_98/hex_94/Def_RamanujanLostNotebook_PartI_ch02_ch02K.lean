-- Prove2me | Definitions.hex_98.hex_94.Def_RamanujanLostNotebook_PartI_ch02_ch02K
-- name    : RamanujanLostNotebook_PartI_ch02_ch02K
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-10-11T09:35:54.002171+00:00
-- url     : https://prove2.me/theorems/9894276e-a12d-48b7-9898-545a6083ba0e
-- title:
--   Ramanujan's Lost Notebook Part I, Ch. 2: ch02K
-- statement:
--   The real k-parameter R(q) R(q^2)^2 of (2.6.15), p.81, on 0<q<1. It is positive and below sqrt(5)-2, so 1-k and 1+k do not vanish.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 2.

import Mathlib
import Definitions.hex_33.hex_1a.Def_RamanujanLostNotebook_PartI_ch02_ch02RReal

noncomputable section

namespace RamanujanLostNotebook.PartI

/-- The real k-parameter R(q) R(q^2)^2 of (2.6.15), p.81, on 0<q<1. It is positive and below sqrt(5)-2, so 1-k and 1+k do not vanish. -/
noncomputable def ch02K (q : ℝ) : ℝ := ch02RReal q * ch02RReal (q ^ 2) ^ 2

end RamanujanLostNotebook.PartI

end


