-- Prove2me | Definitions.hex_24.hex_f1.Def_PinwheelDensity_ExactRange_Cert_m4D7_c1
-- name    : PinwheelDensity_ExactRange_Cert_m4D7_c1
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T19:21:56.699133+00:00
-- url     : https://prove2.me/theorems/24f1e7a3-a88d-5dee-b096-319a9b0e25cf
-- title:
--   Certificate words for m4D7_c1
-- statement:
--   Certificate data for the piece m4D7_c1 of the domain covering (density domain $\mathcal D^{(4)}_{7}$, density $\le 17/20$): a balanced binary tree (`BT`) of cyclic words, each with the upper density bounds of the box it dominates (gap criterion, Lemma C.1 of paper 387). Words use the chunk encoding of the coverage checker: 16 letters per natural number, letter $15$ = idle. The data has 1 words.
-- source:
--   Fujiwara–Gutowski–Ouchi–Wolff (mission resource 885), Section 3: domination by finite families of periodic schedules; Arisan (paper 387), Appendix C, Lemma C.1

import Definitions.hex_e2.hex_41.Def_PinwheelDensity_ExactRange_CoverCodec

namespace PinwheelDensity.ExactRange.Cover

set_option maxRecDepth 100000 in
noncomputable def certM4D7_c1 : BT :=
  (lf [5993673232] [(qF 1 4),(qF 1 8),(qF 1 8),(qF 1 8),(qF 1 8),(qF 1 8),(qF 1 8)])

end PinwheelDensity.ExactRange.Cover


