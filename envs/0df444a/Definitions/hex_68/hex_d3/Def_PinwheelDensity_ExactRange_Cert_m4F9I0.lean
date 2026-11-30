-- Prove2me | Definitions.hex_68.hex_d3.Def_PinwheelDensity_ExactRange_Cert_m4F9I0
-- name    : PinwheelDensity_ExactRange_Cert_m4F9I0
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T19:01:53.076442+00:00
-- url     : https://prove2.me/theorems/68d3d050-bcf2-51ec-a644-050c6bdec726
-- title:
--   Certificate words for m4F9I0
-- statement:
--   Certificate data for the piece m4F9I0 of the domain covering (nine-task fold domain for $(m,B)=(4,17/20)$): a balanced binary tree (`BT`) of cyclic words, each with the upper density bounds of the box it dominates (gap criterion, Lemma C.1 of paper 387). Words use the chunk encoding of the coverage checker: 16 letters per natural number, letter $15$ = idle. The data has 1 words.
-- source:
--   Fujiwara–Gutowski–Ouchi–Wolff (mission resource 885), Section 3: domination by finite families of periodic schedules; Arisan (paper 387), Appendix C, Lemma C.1

import Definitions.hex_e2.hex_41.Def_PinwheelDensity_ExactRange_CoverCodec

namespace PinwheelDensity.ExactRange.Cover

set_option maxRecDepth 100000 in
noncomputable def certM4F9I0 : BT :=
  (lf [1655475226192] [(qF 1 5),(qF 1 10),(qF 1 10),(qF 1 10),(qF 1 10),(qF 1 10),(qF 1 10),(qF 1 10),(qF 1 10)])

end PinwheelDensity.ExactRange.Cover


