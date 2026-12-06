-- Prove2me | Definitions.hex_a3.hex_46.Def_RamanujanLostNotebook_PartI_ch03_ch03RRC
-- name    : RamanujanLostNotebook_PartI_ch03_ch03RRC
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-10-11T10:17:47.536419+00:00
-- url     : https://prove2.me/theorems/a3463f39-1115-45ec-b9a4-af9ff3733a18
-- title:
--   Ramanujan's Lost Notebook Part I, Ch. 3: ch03RRC
-- statement:
--   C(q)=1/F(q), (3.1.2), p. 85. Statements using it assert F(q)≠0
--   in the conclusion, along with differentiability when taking its derivative.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 3.

import Mathlib
import Definitions.hex_c9.hex_70.Def_RamanujanLostNotebook_PartI_ch03_ch03RRF

noncomputable section

namespace RamanujanLostNotebook.PartI

/-- C(q)=1/F(q), (3.1.2), p. 85. Statements using it assert F(q)≠0
in the conclusion, along with differentiability when taking its derivative. -/
noncomputable def ch03RRC (q : ℂ) : ℂ :=
  1 / ch03RRF q

end RamanujanLostNotebook.PartI

end


