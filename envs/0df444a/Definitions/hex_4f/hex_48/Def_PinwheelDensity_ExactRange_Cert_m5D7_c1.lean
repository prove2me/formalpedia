-- Prove2me | Definitions.hex_4f.hex_48.Def_PinwheelDensity_ExactRange_Cert_m5D7_c1
-- name    : PinwheelDensity_ExactRange_Cert_m5D7_c1
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T17:38:32.236746+00:00
-- url     : https://prove2.me/theorems/4f481c40-fcd3-532c-993b-70719b013502
-- title:
--   Certificate words for m5D7_c1
-- statement:
--   Certificate data for the piece m5D7_c1 of the domain covering (density domain $\mathcal D^{(5)}_{7}$, density $\le 13/15$): a balanced binary tree (`BT`) of cyclic words, each with the upper density bounds of the box it dominates (gap criterion, Lemma C.1 of paper 387). Words use the chunk encoding of the coverage checker: 16 letters per natural number, letter $15$ = idle. The data has 1 words.
-- source:
--   Fujiwara–Gutowski–Ouchi–Wolff (mission resource 885), Section 3: domination by finite families of periodic schedules; Arisan (paper 387), Appendix C, Lemma C.1

import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck

namespace PinwheelDensity.ExactRange.Cover

set_option maxRecDepth 100000 in
/-- Certificate words and boxes for m5D7_c1. -/
noncomputable def certM5D7_c1 : BT :=
  (.leaf [1178169582595] [⟨1, 5, false⟩, ⟨1, 5, false⟩, ⟨1, 5, false⟩, ⟨1, 10, false⟩, ⟨1, 10, false⟩, ⟨1, 10, false⟩, ⟨1, 10, false⟩])

end PinwheelDensity.ExactRange.Cover


