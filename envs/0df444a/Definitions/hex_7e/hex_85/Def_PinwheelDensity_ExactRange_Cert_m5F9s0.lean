-- Prove2me | Definitions.hex_7e.hex_85.Def_PinwheelDensity_ExactRange_Cert_m5F9s0
-- name    : PinwheelDensity_ExactRange_Cert_m5F9s0
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T17:34:50.534655+00:00
-- url     : https://prove2.me/theorems/7e855648-3d88-5bed-9951-4e8568606d08
-- title:
--   Certificate words for m5F9s0
-- statement:
--   A finite list of cyclic words for the domain covering of the nine-task fold domain (potential at most $13/15$, density at most $13/15$ plus half the largest density, maximum density $1/5$), slice m5F9s0, stored as a balanced binary tree (`BT`). Each leaf holds one word, in the chunk encoding of the coverage checker (16 letters per natural number, letter $15$ = idle), and the upper density bounds of the box the word dominates (gap criterion, Lemma C.1 of paper 387). The data has 1 words.
-- source:
--   Fujiwara–Gutowski–Ouchi–Wolff (mission resource 885), Section 3: domination by finite families of periodic schedules; Arisan (paper 387), Appendix C, Lemma C.1

import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck

namespace PinwheelDensity.ExactRange.Cover

set_option maxRecDepth 100000 in
/-- Certificate words and boxes for m5F9s0. -/
noncomputable def certM5F9s0 : BT :=
  (.leaf [1655475226192] [⟨1, 5, false⟩, ⟨1, 10, false⟩, ⟨1, 10, false⟩, ⟨1, 10, false⟩, ⟨1, 10, false⟩, ⟨1, 10, false⟩, ⟨1, 10, false⟩, ⟨1, 10, false⟩, ⟨1, 10, false⟩])

end PinwheelDensity.ExactRange.Cover


