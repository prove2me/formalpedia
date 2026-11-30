-- Prove2me | Definitions.hex_55.hex_c0.Def_CK_CKLaneC_RSC2_S05_Top_q00_t028
-- name    : CK_CKLaneC_RSC2_S05_Top_q00_t028
-- status  : Definition
-- author  : @tianyipeng
-- created : 2026-10-07T01:51:42.048975+00:00
-- url     : https://prove2.me/theorems/55c0fc68-f6a7-42ed-be2f-8d70361bfefe
-- title:
--   Courtade–Kumar proof module `CKLaneC.RSC2.S05_Top (subtrees t_028)` (transplant)
-- statement:
--   Verbatim transplant of the Lean module `CKLaneC.RSC2.S05_Top (subtrees t_028)` of the machine-checked proof of the general Courtade–Kumar theorem (the most informative Boolean function conjecture), so that the complete proof can be verified on this platform.
--
--   It is the original source with only two mechanical changes. Imports of project modules are redirected to their transplanted bundles `Definitions.Def_CK_*`. Declarations that already exist in earlier platform definition bundles of this mission are removed, and those bundles are imported instead, so every constant keeps a single platform identity.
--
--   The module contains both definitions and the lemmas proved alongside them in the source. They are kept together so the transplant stays faithful and every proof is re-checked by the server.
--
--   Source: Z. Chen, A. Gohari, A. Javanmard, H. Lin, V. Mirrokni, C. Nair, D. P. Woodruff, *A Proof of the Most Informative Boolean Function Conjecture*, arXiv:2609.24931 (2026). Lean development: https://github.com/dpwoodru/general-courtade-kumar-lean (Apache-2.0), module `CKLaneC.RSC2.S05_Top (subtrees t_028)` from release v1.0 (`sources_v3.tar.zst`).
-- source:
--   arXiv:2609.24931; https://github.com/dpwoodru/general-courtade-kumar-lean release v1.0, module CKLaneC.RSC2.S05_Top (subtrees t_028) (browse copy where available: https://github.com/dpwoodru/general-courtade-kumar-lean/blob/04b6fc3f75b10c3c43702a883ddf888b0608a9a0/browse/CKLaneC/RSC2/S05_Top (subtrees t_028).lean)

import Definitions.hex_b1.hex_a6.Def_CK_CKLaneC_RSCell_RegionI
import Definitions.hex_e5.hex_ca.Def_CK_CKLaneC_RSC2_S05_0087
import Definitions.hex_7f.hex_36.Def_CK_CKLaneC_RSC2_S05_0088
import Definitions.hex_1d.hex_3d.Def_CK_CKLaneC_RSC2_S05_0089
import Definitions.hex_15.hex_84.Def_CK_CKLaneC_RSC2_S05_0090
import Definitions.hex_3b.hex_fb.Def_CK_CKLaneC_RSC2_S05_0091
import Definitions.hex_f6.hex_29.Def_CK_CKLaneC_RSC2_S05_0092

/-! RA-stat cover: subtree of the root assembly of CKLaneC.RSC2.S05_Top (split by rsc2tree.py; term verbatim). -/

namespace CKLaneC.RSC2.S05_Top
open CKLaneC.RSCell

theorem t_028 : RegionPosI 18014398509481984 36028797018963968 0 4611686018427387904 9223372036854775808 13835058055282163712 :=
  (RegionPosI.split_b 27021597764222976 (RegionPosI.split_b 22517998136852480 (RegionPosI.split_s 11529215046068469760 CKLaneC.RSC2.S05_0087.region CKLaneC.RSC2.S05_0088.region) (RegionPosI.split_s 11529215046068469760 CKLaneC.RSC2.S05_0089.region CKLaneC.RSC2.S05_0090.region)) (RegionPosI.split_s 11529215046068469760 CKLaneC.RSC2.S05_0091.region CKLaneC.RSC2.S05_0092.region))

end CKLaneC.RSC2.S05_Top


