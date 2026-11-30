-- Prove2me | Definitions.hex_1a.hex_64.Def_PinwheelDensity_ExactRange_Cert_m5D1
-- name    : PinwheelDensity_ExactRange_Cert_m5D1
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T17:32:39.9474+00:00
-- url     : https://prove2.me/theorems/1a643f47-45d3-5a86-bd94-dbca8b48b279
-- title:
--   Certificate words for m5D1
-- statement:
--   A finite list of cyclic words for the domain covering of $\mathcal D^{(5)}_{1}$ (dimension $1$, density bound $13/15$, maximum density $1/5$), stored as a balanced binary tree (`BT`). Each leaf holds one word, in the chunk encoding of the coverage checker (16 letters per natural number, letter $15$ = idle), and the list of upper density bounds of the box the word dominates (Lemma C.1 of the source, the gap criterion). The data has 1 words.
-- source:
--   Fujiwara–Gutowski–Ouchi–Wolff (mission resource 885), Section 3: domination by finite families of periodic schedules; Arisan (paper 387), Appendix C, Lemma C.1

import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck

namespace PinwheelDensity.ExactRange.Cover

set_option maxRecDepth 100000 in
/-- Certificate words and boxes for the domain m5D1. -/
noncomputable def certM5D1 : BT :=
  (.leaf [16] [⟨1, 1, false⟩])

end PinwheelDensity.ExactRange.Cover


