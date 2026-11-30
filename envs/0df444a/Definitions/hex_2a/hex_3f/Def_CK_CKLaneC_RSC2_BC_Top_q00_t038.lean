-- Prove2me | Definitions.hex_2a.hex_3f.Def_CK_CKLaneC_RSC2_BC_Top_q00_t038
-- name    : CK_CKLaneC_RSC2_BC_Top_q00_t038
-- status  : Definition
-- author  : @tianyipeng
-- created : 2026-10-06T14:14:44.973761+00:00
-- url     : https://prove2.me/theorems/2a3fa9ee-6888-4438-b3c7-8c0fdbf9a2e9
-- title:
--   Courtade–Kumar proof module `CKLaneC.RSC2.BC_Top (subtrees t_038)` (transplant)
-- statement:
--   Verbatim transplant of the Lean module `CKLaneC.RSC2.BC_Top (subtrees t_038)` of the machine-checked proof of the general Courtade–Kumar theorem (the most informative Boolean function conjecture), so that the complete proof can be verified on this platform.
--
--   It is the original source with only two mechanical changes. Imports of project modules are redirected to their transplanted bundles `Definitions.Def_CK_*`. Declarations that already exist in earlier platform definition bundles of this mission are removed, and those bundles are imported instead, so every constant keeps a single platform identity.
--
--   The module contains both definitions and the lemmas proved alongside them in the source. They are kept together so the transplant stays faithful and every proof is re-checked by the server.
--
--   Source: Z. Chen, A. Gohari, A. Javanmard, H. Lin, V. Mirrokni, C. Nair, D. P. Woodruff, *A Proof of the Most Informative Boolean Function Conjecture*, arXiv:2609.24931 (2026). Lean development: https://github.com/dpwoodru/general-courtade-kumar-lean (Apache-2.0), module `CKLaneC.RSC2.BC_Top (subtrees t_038)` from release v1.0 (`sources_v3.tar.zst`).
-- source:
--   arXiv:2609.24931; https://github.com/dpwoodru/general-courtade-kumar-lean release v1.0, module CKLaneC.RSC2.BC_Top (subtrees t_038) (browse copy where available: https://github.com/dpwoodru/general-courtade-kumar-lean/blob/04b6fc3f75b10c3c43702a883ddf888b0608a9a0/browse/CKLaneC/RSC2/BC_Top (subtrees t_038).lean)

import Definitions.hex_b1.hex_a6.Def_CK_CKLaneC_RSCell_RegionI
import Definitions.hex_7a.hex_e6.Def_CK_CKLaneC_RSC2_BC_0058
import Definitions.hex_1a.hex_00.Def_CK_CKLaneC_RSC2_BC_0059
import Definitions.hex_76.hex_9c.Def_CK_CKLaneC_RSC2_BC_0060

/-! RA-stat cover: subtree of the root assembly of CKLaneC.RSC2.BC_Top (split by rsc2tree.py; term verbatim). -/

namespace CKLaneC.RSC2.BC_Top
open CKLaneC.RSCell

theorem t_038 : RegionPosI 6917529027641081856 7493989779944505344 13835058055282163712 16140901064495857664 2305843009213693952 6341068275337658368 :=
  (RegionPosI.split_s 4323455642275676160 (RegionPosI.split_b 7205759403792793600 CKLaneC.RSC2.BC_0058.region CKLaneC.RSC2.BC_0059.region) CKLaneC.RSC2.BC_0060.region)

end CKLaneC.RSC2.BC_Top


