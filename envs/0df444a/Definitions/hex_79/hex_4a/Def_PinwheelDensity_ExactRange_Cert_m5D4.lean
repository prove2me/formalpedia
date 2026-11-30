-- Prove2me | Definitions.hex_79.hex_4a.Def_PinwheelDensity_ExactRange_Cert_m5D4
-- name    : PinwheelDensity_ExactRange_Cert_m5D4
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T17:32:39.851132+00:00
-- url     : https://prove2.me/theorems/794a1836-c541-563d-8e75-d0e3600d32e0
-- title:
--   Certificate words for m5D4
-- statement:
--   A finite list of cyclic words for the domain covering of $\mathcal D^{(5)}_{4}$ (dimension $4$, density bound $13/15$, maximum density $1/5$), stored as a balanced binary tree (`BT`). Each leaf holds one word, in the chunk encoding of the coverage checker (16 letters per natural number, letter $15$ = idle), and the list of upper density bounds of the box the word dominates (Lemma C.1 of the source, the gap criterion). The data has 1 words.
-- source:
--   Fujiwara–Gutowski–Ouchi–Wolff (mission resource 885), Section 3: domination by finite families of periodic schedules; Arisan (paper 387), Appendix C, Lemma C.1

import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck

namespace PinwheelDensity.ExactRange.Cover

set_option maxRecDepth 100000 in
/-- Certificate words and boxes for the domain m5D4. -/
noncomputable def certM5D4 : BT :=
  (.leaf [70192] [⟨1, 4, false⟩, ⟨1, 4, false⟩, ⟨1, 4, false⟩, ⟨1, 4, false⟩])

end PinwheelDensity.ExactRange.Cover


