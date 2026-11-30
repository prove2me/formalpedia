-- Prove2me | Definitions.hex_26.hex_1a.Def_CK_CKLaneC_RSC2_S01_0294
-- name    : CK_CKLaneC_RSC2_S01_0294
-- status  : Definition
-- author  : @tianyipeng
-- created : 2026-10-05T17:23:50.495978+00:00
-- url     : https://prove2.me/theorems/261a2009-0dfb-4e2e-bba0-32af5c445768
-- title:
--   Courtade–Kumar proof module `CKLaneC.RSC2.S01_0294` (transplant)
-- statement:
--   Verbatim transplant of the Lean module `CKLaneC.RSC2.S01_0294` of the machine-checked proof of the general Courtade–Kumar theorem (the most informative Boolean function conjecture), so that the complete proof can be verified on this platform.
--
--   It is the original source with only two mechanical changes. Imports of project modules are redirected to their transplanted bundles `Definitions.Def_CK_*`. Declarations that already exist in earlier platform definition bundles of this mission are removed, and those bundles are imported instead, so every constant keeps a single platform identity.
--
--   The module contains both definitions and the lemmas proved alongside them in the source. They are kept together so the transplant stays faithful and every proof is re-checked by the server.
--
--   Source: Z. Chen, A. Gohari, A. Javanmard, H. Lin, V. Mirrokni, C. Nair, D. P. Woodruff, *A Proof of the Most Informative Boolean Function Conjecture*, arXiv:2609.24931 (2026). Lean development: https://github.com/dpwoodru/general-courtade-kumar-lean (Apache-2.0), module `CKLaneC.RSC2.S01_0294` from release v1.0 (`sources_v3.tar.zst`).
-- source:
--   arXiv:2609.24931; https://github.com/dpwoodru/general-courtade-kumar-lean release v1.0, module CKLaneC.RSC2.S01_0294 (browse copy where available: https://github.com/dpwoodru/general-courtade-kumar-lean/blob/04b6fc3f75b10c3c43702a883ddf888b0608a9a0/browse/CKLaneC/RSC2/S01_0294.lean)

import Definitions.hex_a9.hex_68.Def_CK_CKLaneC_RSC2_S01_0294_q00

namespace CKLaneC.RSC2.S01_0294
open CKLaneC.TM3 CKLaneC.RSCell
theorem region : RegionPosI 1407374883553280 1688849860263936 4611686018427387904 9223372036854775808 16140901064495857664 18446744073709551616 :=
  (RegionPosI.split_b 1548112371908608 (RegionPosI.split_s 17293822569102704640 (RegionPosI.split_b 1477743627730944 (RegionPosI.of_check c0 q0 ok_0 1407374883553280 1477743627730944 4611686018427387904 9223372036854775808 16140901064495857664 17293822569102704640 (by decide +kernel)) (RegionPosI.of_check c1 q1 ok_1 1477743627730944 1548112371908608 4611686018427387904 9223372036854775808 16140901064495857664 17293822569102704640 (by decide +kernel))) (RegionPosI.split_b 1477743627730944 (RegionPosI.of_check c2 q2 ok_2 1407374883553280 1477743627730944 4611686018427387904 9223372036854775808 17293822569102704640 18446744073709551616 (by decide +kernel)) (RegionPosI.of_check c3 q3 ok_3 1477743627730944 1548112371908608 4611686018427387904 9223372036854775808 17293822569102704640 18446744073709551616 (by decide +kernel)))) (RegionPosI.split_s 17293822569102704640 (RegionPosI.split_b 1618481116086272 (RegionPosI.of_check c4 q4 ok_4 1548112371908608 1618481116086272 4611686018427387904 9223372036854775808 16140901064495857664 17293822569102704640 (by decide +kernel)) (RegionPosI.of_check c5 q5 ok_5 1618481116086272 1688849860263936 4611686018427387904 9223372036854775808 16140901064495857664 17293822569102704640 (by decide +kernel))) (RegionPosI.split_b 1618481116086272 (RegionPosI.of_check c6 q6 ok_6 1548112371908608 1618481116086272 4611686018427387904 9223372036854775808 17293822569102704640 18446744073709551616 (by decide +kernel)) (RegionPosI.of_check c7 q7 ok_7 1618481116086272 1688849860263936 4611686018427387904 9223372036854775808 17293822569102704640 18446744073709551616 (by decide +kernel)))))

end CKLaneC.RSC2.S01_0294


