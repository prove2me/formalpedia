-- Prove2me | Definitions.hex_18.hex_2b.Def_PinwheelDensity_ExactRange_Cert_m5PB0_w0
-- name    : PinwheelDensity_ExactRange_Cert_m5PB0_w0
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T21:35:31.982915+00:00
-- url     : https://prove2.me/theorems/182bdfba-c132-561d-a32d-f1a7e4f8f0a3
-- title:
--   Certificate words m5PB0, group 0
-- statement:
--   Group 0 of the certificate words for the covering m5PB0 (balanced ten-task potential domain for $(m,B)=(5,13/15)$): a balanced binary tree (`BT`) of 1 cyclic words, each with the upper density bounds of the box it is claimed to dominate (gap criterion, Lemma C.1 of paper 387). Words use the chunk encoding of the coverage checker: 16 letters per natural number, letter $15$ = idle. Validity is the separate theorem `certOK_m5PB0_w0`.
-- source:
--   Fujiwara–Gutowski–Ouchi–Wolff (mission resource 885), Section 3 (domination by finite families of periodic schedules); Arisan (paper 387), Lemma C.1

import Definitions.hex_e2.hex_41.Def_PinwheelDensity_ExactRange_CoverCodec

namespace PinwheelDensity.ExactRange.Cover

set_option maxRecDepth 100000 in
noncomputable def certM5PB0W0 : BT :=
  (lf [1737372098896] [(qF 1 10),(qF 1 10),(qF 1 10),(qF 1 10),(qF 1 10),(qF 1 10),(qF 1 10),(qF 1 10),(qF 1 10),(qF 1 10)])

end PinwheelDensity.ExactRange.Cover


