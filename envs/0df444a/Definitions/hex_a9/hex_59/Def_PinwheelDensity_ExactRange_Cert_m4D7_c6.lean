-- Prove2me | Definitions.hex_a9.hex_59.Def_PinwheelDensity_ExactRange_Cert_m4D7_c6
-- name    : PinwheelDensity_ExactRange_Cert_m4D7_c6
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T19:22:01.942346+00:00
-- url     : https://prove2.me/theorems/a9590fb1-c280-5d12-84ae-b344256352a1
-- title:
--   Certificate words for m4D7_c6
-- statement:
--   Certificate data for the piece m4D7_c6 of the domain covering (density domain $\mathcal D^{(4)}_{7}$, density $\le 17/20$): a balanced binary tree (`BT`) of cyclic words, each with the upper density bounds of the box it dominates (gap criterion, Lemma C.1 of paper 387). Words use the chunk encoding of the coverage checker: 16 letters per natural number, letter $15$ = idle. The data has 1 words.
-- source:
--   Fujiwara–Gutowski–Ouchi–Wolff (mission resource 885), Section 3: domination by finite families of periodic schedules; Arisan (paper 387), Appendix C, Lemma C.1

import Definitions.hex_e2.hex_41.Def_PinwheelDensity_ExactRange_CoverCodec

namespace PinwheelDensity.ExactRange.Cover

set_option maxRecDepth 100000 in
noncomputable def certM4D7_c6 : BT :=
  (lf [2033474052200066322817179500720969715525665960464] [(qF 1 4),(qF 3 20),(qF 3 20),(qF 3 20),(qF 3 20),(qF 3 40),(qF 3 40)])

end PinwheelDensity.ExactRange.Cover


