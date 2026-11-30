-- Prove2me | Definitions.hex_eb.hex_cb.Def_CK_CKLaneC_RSC2_S10_0045
-- name    : CK_CKLaneC_RSC2_S10_0045
-- status  : Definition
-- author  : @tianyipeng
-- created : 2026-10-05T20:44:07.847815+00:00
-- url     : https://prove2.me/theorems/ebcbbd9e-3adb-4ca0-a814-2e3560fbce5a
-- title:
--   Courtade–Kumar proof module `CKLaneC.RSC2.S10_0045` (transplant)
-- statement:
--   Verbatim transplant of the Lean module `CKLaneC.RSC2.S10_0045` of the machine-checked proof of the general Courtade–Kumar theorem (the most informative Boolean function conjecture), so that the complete proof can be verified on this platform.
--
--   It is the original source with only two mechanical changes. Imports of project modules are redirected to their transplanted bundles `Definitions.Def_CK_*`. Declarations that already exist in earlier platform definition bundles of this mission are removed, and those bundles are imported instead, so every constant keeps a single platform identity.
--
--   The module contains both definitions and the lemmas proved alongside them in the source. They are kept together so the transplant stays faithful and every proof is re-checked by the server.
--
--   Source: Z. Chen, A. Gohari, A. Javanmard, H. Lin, V. Mirrokni, C. Nair, D. P. Woodruff, *A Proof of the Most Informative Boolean Function Conjecture*, arXiv:2609.24931 (2026). Lean development: https://github.com/dpwoodru/general-courtade-kumar-lean (Apache-2.0), module `CKLaneC.RSC2.S10_0045` from release v1.0 (`sources_v3.tar.zst`).
-- source:
--   arXiv:2609.24931; https://github.com/dpwoodru/general-courtade-kumar-lean release v1.0, module CKLaneC.RSC2.S10_0045 (browse copy where available: https://github.com/dpwoodru/general-courtade-kumar-lean/blob/04b6fc3f75b10c3c43702a883ddf888b0608a9a0/browse/CKLaneC/RSC2/S10_0045.lean)

import Definitions.hex_0c.hex_c5.Def_CK_CKLaneC_RSC2_S10_0045_q00

namespace CKLaneC.RSC2.S10_0045
open CKLaneC.TM3 CKLaneC.RSCell
theorem region : RegionPosI 864691128455135232 1152921504606846976 4611686018427387904 9223372036854775808 9223372036854775808 13835058055282163712 :=
  (RegionPosI.split_s 11529215046068469760 (RegionPosI.split_b 1008806316530991104 (RegionPosI.split_s 10376293541461622784 (RegionPosI.of_check c0 q0 ok_0 864691128455135232 1008806316530991104 4611686018427387904 9223372036854775808 9223372036854775808 10376293541461622784 (by decide +kernel)) (RegionPosI.of_check c1 q1 ok_1 864691128455135232 1008806316530991104 4611686018427387904 9223372036854775808 10376293541461622784 11529215046068469760 (by decide +kernel))) (RegionPosI.split_s 10376293541461622784 (RegionPosI.of_check c2 q2 ok_2 1008806316530991104 1152921504606846976 4611686018427387904 9223372036854775808 9223372036854775808 10376293541461622784 (by decide +kernel)) (RegionPosI.of_check c3 q3 ok_3 1008806316530991104 1152921504606846976 4611686018427387904 9223372036854775808 10376293541461622784 11529215046068469760 (by decide +kernel)))) (RegionPosI.split_b 1008806316530991104 (RegionPosI.split_s 12682136550675316736 (RegionPosI.of_check c4 q4 ok_4 864691128455135232 1008806316530991104 4611686018427387904 9223372036854775808 11529215046068469760 12682136550675316736 (by decide +kernel)) (RegionPosI.of_check c5 q5 ok_5 864691128455135232 1008806316530991104 4611686018427387904 9223372036854775808 12682136550675316736 13835058055282163712 (by decide +kernel))) (RegionPosI.split_s 12682136550675316736 (RegionPosI.of_check c6 q6 ok_6 1008806316530991104 1152921504606846976 4611686018427387904 9223372036854775808 11529215046068469760 12682136550675316736 (by decide +kernel)) (RegionPosI.of_check c7 q7 ok_7 1008806316530991104 1152921504606846976 4611686018427387904 9223372036854775808 12682136550675316736 13835058055282163712 (by decide +kernel)))))

end CKLaneC.RSC2.S10_0045


