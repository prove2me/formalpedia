-- Prove2me | Definitions.hex_ea.hex_d5.Def_PinwheelDensity_ExactRange_Cert_m5D7b_c0
-- name    : PinwheelDensity_ExactRange_Cert_m5D7b_c0
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T18:04:27.999136+00:00
-- url     : https://prove2.me/theorems/ead522c6-e3e2-5cc9-878c-565cbeec4427
-- title:
--   Certificate words for m5D7b_c0
-- statement:
--   Certificate data for the piece m5D7b_c0 of the domain covering (density domain $\mathcal D^{(5)}_{7}$, density $\le 13/15$): a balanced binary tree (`BT`) of cyclic words, each with the upper density bounds of the box it dominates (gap criterion, Lemma C.1 of paper 387). Words use the chunk encoding of the coverage checker: 16 letters per natural number, letter $15$ = idle. The data has 1 words.
-- source:
--   Fujiwara–Gutowski–Ouchi–Wolff (mission resource 885), Section 3: domination by finite families of periodic schedules; Arisan (paper 387), Appendix C, Lemma C.1

import Definitions.hex_e2.hex_41.Def_PinwheelDensity_ExactRange_CoverCodec

namespace PinwheelDensity.ExactRange.Cover

set_option maxRecDepth 100000 in
noncomputable def certM5D7b_c0 : BT :=
  (lf [1374249008322777664] [(qF 1 5),(qF 1 5),(qF 1 5),(qF 1 5),(qF 1 15),(qF 1 15),(qF 1 15)])

end PinwheelDensity.ExactRange.Cover


