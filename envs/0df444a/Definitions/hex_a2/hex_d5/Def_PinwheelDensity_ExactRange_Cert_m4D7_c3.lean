-- Prove2me | Definitions.hex_a2.hex_d5.Def_PinwheelDensity_ExactRange_Cert_m4D7_c3
-- name    : PinwheelDensity_ExactRange_Cert_m4D7_c3
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T19:21:59.568459+00:00
-- url     : https://prove2.me/theorems/a2d5227e-ef1d-563f-8421-65f865aed240
-- title:
--   Certificate words for m4D7_c3
-- statement:
--   Certificate data for the piece m4D7_c3 of the domain covering (density domain $\mathcal D^{(4)}_{7}$, density $\le 17/20$): a balanced binary tree (`BT`) of cyclic words, each with the upper density bounds of the box it dominates (gap criterion, Lemma C.1 of paper 387). Words use the chunk encoding of the coverage checker: 16 letters per natural number, letter $15$ = idle. The data has 1 words.
-- source:
--   Fujiwara–Gutowski–Ouchi–Wolff (mission resource 885), Section 3: domination by finite families of periodic schedules; Arisan (paper 387), Appendix C, Lemma C.1

import Definitions.hex_e2.hex_41.Def_PinwheelDensity_ExactRange_CoverCodec

namespace PinwheelDensity.ExactRange.Cover

set_option maxRecDepth 100000 in
noncomputable def certM4D7_c3 : BT :=
  (lf [123151352791235405007905983905333735863600024491389802443777550829259777651216, 153392404383448789606185290009737126883049175658542528960963491073392220636722, 627460199816862801413794585980867593516746754169882590572013575750031712516] [(qF 17 95),(qF 17 95),(qF 17 95),(qF 17 95),(qF 2 19),(qF 17 190),(qF 17 190)])

end PinwheelDensity.ExactRange.Cover


