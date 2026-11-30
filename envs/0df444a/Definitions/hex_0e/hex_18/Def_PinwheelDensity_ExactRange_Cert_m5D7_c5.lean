-- Prove2me | Definitions.hex_0e.hex_18.Def_PinwheelDensity_ExactRange_Cert_m5D7_c5
-- name    : PinwheelDensity_ExactRange_Cert_m5D7_c5
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T17:38:44.200774+00:00
-- url     : https://prove2.me/theorems/0e18473e-649e-434b-8f5d-ab77482d1fda
-- title:
--   Certificate words for m5D7_c5
-- statement:
--   Certificate data for the piece m5D7_c5 of the domain covering (density domain $\mathcal D^{(5)}_{7}$, density $\le 13/15$): a balanced binary tree (`BT`) of cyclic words, each with the upper density bounds of the box it dominates (gap criterion, Lemma C.1 of paper 387). Words use the chunk encoding of the coverage checker: 16 letters per natural number, letter $15$ = idle. The data has 1 words.
-- source:
--   Fujiwara–Gutowski–Ouchi–Wolff (mission resource 885), Section 3: domination by finite families of periodic schedules; Arisan (paper 387), Appendix C, Lemma C.1

import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck

namespace PinwheelDensity.ExactRange.Cover

set_option maxRecDepth 100000 in
/-- Certificate words and boxes for m5D7_c5. -/
noncomputable def certM5D7_c5 : BT :=
  (.leaf [70081593698] [⟨2, 9, false⟩, ⟨2, 9, false⟩, ⟨1, 9, false⟩, ⟨1, 9, false⟩, ⟨1, 9, false⟩, ⟨1, 9, false⟩, ⟨1, 9, false⟩])

end PinwheelDensity.ExactRange.Cover


