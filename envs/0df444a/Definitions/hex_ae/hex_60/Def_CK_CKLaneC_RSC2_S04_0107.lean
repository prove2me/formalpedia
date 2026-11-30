-- Prove2me | Definitions.hex_ae.hex_60.Def_CK_CKLaneC_RSC2_S04_0107
-- name    : CK_CKLaneC_RSC2_S04_0107
-- status  : Definition
-- author  : @tianyipeng
-- created : 2026-10-05T03:36:09.850885+00:00
-- url     : https://prove2.me/theorems/ae60aa1f-00bd-4d63-be36-c6cceac1fdd1
-- title:
--   Courtade–Kumar proof module `CKLaneC.RSC2.S04_0107` (transplant)
-- statement:
--   Verbatim transplant of the Lean module `CKLaneC.RSC2.S04_0107` of the machine-checked proof of the general Courtade–Kumar theorem (the most informative Boolean function conjecture), so that the complete proof can be verified on this platform.
--
--   It is the original source with only two mechanical changes. Imports of project modules are redirected to their transplanted bundles `Definitions.Def_CK_*`. Declarations that already exist in earlier platform definition bundles of this mission are removed, and those bundles are imported instead, so every constant keeps a single platform identity.
--
--   The module contains both definitions and the lemmas proved alongside them in the source. They are kept together so the transplant stays faithful and every proof is re-checked by the server.
--
--   Source: Z. Chen, A. Gohari, A. Javanmard, H. Lin, V. Mirrokni, C. Nair, D. P. Woodruff, *A Proof of the Most Informative Boolean Function Conjecture*, arXiv:2609.24931 (2026). Lean development: https://github.com/dpwoodru/general-courtade-kumar-lean (Apache-2.0), module `CKLaneC.RSC2.S04_0107` from release v1.0 (`sources_v3.tar.zst`).
-- source:
--   arXiv:2609.24931; https://github.com/dpwoodru/general-courtade-kumar-lean release v1.0, module CKLaneC.RSC2.S04_0107 (browse copy where available: https://github.com/dpwoodru/general-courtade-kumar-lean/blob/04b6fc3f75b10c3c43702a883ddf888b0608a9a0/browse/CKLaneC/RSC2/S04_0107.lean)

import Definitions.hex_05.hex_ca.Def_CK_CKLaneC_RSC2_S04_0107_q00

namespace CKLaneC.RSC2.S04_0107
open CKLaneC.TM3 CKLaneC.RSCell
theorem region : RegionPosI 9007199254740992 11258999068426240 0 4611686018427387904 11529215046068469760 13835058055282163712 :=
  (RegionPosI.split_b 10133099161583616 (RegionPosI.split_s 12682136550675316736 (RegionPosI.split_b 9570149208162304 (RegionPosI.of_check c0 q0 ok_0 9007199254740992 9570149208162304 0 4611686018427387904 11529215046068469760 12682136550675316736 (by decide +kernel)) (RegionPosI.of_check c1 q1 ok_1 9570149208162304 10133099161583616 0 4611686018427387904 11529215046068469760 12682136550675316736 (by decide +kernel))) (RegionPosI.split_b 9570149208162304 (RegionPosI.of_check c2 q2 ok_2 9007199254740992 9570149208162304 0 4611686018427387904 12682136550675316736 13835058055282163712 (by decide +kernel)) (RegionPosI.of_check c3 q3 ok_3 9570149208162304 10133099161583616 0 4611686018427387904 12682136550675316736 13835058055282163712 (by decide +kernel)))) (RegionPosI.split_s 12682136550675316736 (RegionPosI.split_b 10696049115004928 (RegionPosI.of_check c4 q4 ok_4 10133099161583616 10696049115004928 0 4611686018427387904 11529215046068469760 12682136550675316736 (by decide +kernel)) (RegionPosI.of_check c5 q5 ok_5 10696049115004928 11258999068426240 0 4611686018427387904 11529215046068469760 12682136550675316736 (by decide +kernel))) (RegionPosI.split_b 10696049115004928 (RegionPosI.of_check c6 q6 ok_6 10133099161583616 10696049115004928 0 4611686018427387904 12682136550675316736 13835058055282163712 (by decide +kernel)) (RegionPosI.of_check c7 q7 ok_7 10696049115004928 11258999068426240 0 4611686018427387904 12682136550675316736 13835058055282163712 (by decide +kernel)))))

end CKLaneC.RSC2.S04_0107


