-- Prove2me | Definitions.hex_5b.hex_d9.Def_PinwheelDensity_ExactRange_Cert_m4D3
-- name    : PinwheelDensity_ExactRange_Cert_m4D3
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T17:30:35.781699+00:00
-- url     : https://prove2.me/theorems/5bd9b2b4-b5ef-41fc-8059-396f41d1d7fe
-- title:
--   Certificate words for m4D3
-- statement:
--   A finite list of cyclic words for the domain covering of $\mathcal D^{(4)}_{3}$ (dimension $3$, density bound $17/20$, maximum density $1/4$), stored as a balanced binary tree (`BT`). Each leaf holds one word, in the chunk encoding of the coverage checker (16 letters per natural number, letter $15$ = idle), and the list of upper density bounds of the box the word dominates (Lemma C.1 of the source, the gap criterion). The data has 1 words.
-- source:
--   Fujiwara–Gutowski–Ouchi–Wolff (mission resource 885), Section 3: domination by finite families of periodic schedules; Arisan (paper 387), Appendix C, Lemma C.1

import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck

namespace PinwheelDensity.ExactRange.Cover

set_option maxRecDepth 100000 in
/-- Certificate words and boxes for the domain m4D3. -/
noncomputable def certM4D3 : BT :=
  (.leaf [4609] [⟨1, 3, false⟩, ⟨1, 3, false⟩, ⟨1, 3, false⟩])

end PinwheelDensity.ExactRange.Cover


