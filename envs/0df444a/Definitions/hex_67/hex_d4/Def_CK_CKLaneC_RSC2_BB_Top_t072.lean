-- Prove2me | Definitions.hex_67.hex_d4.Def_CK_CKLaneC_RSC2_BB_Top_t072
-- name    : CK_CKLaneC_RSC2_BB_Top_t072
-- status  : Definition
-- author  : @tianyipeng
-- created : 2026-10-07T00:11:10.861101+00:00
-- url     : https://prove2.me/theorems/67d402b0-e171-496f-b324-9c446dfc57e7
-- title:
--   Courtade–Kumar proof module `CKLaneC.RSC2.BB_Top (subtrees t_072)` (transplant)
-- statement:
--   Verbatim transplant of the Lean module `CKLaneC.RSC2.BB_Top (subtrees t_072)` of the machine-checked proof of the general Courtade–Kumar theorem (the most informative Boolean function conjecture), so that the complete proof can be verified on this platform.
--
--   It is the original source with only two mechanical changes. Imports of project modules are redirected to their transplanted bundles `Definitions.Def_CK_*`. Declarations that already exist in earlier platform definition bundles of this mission are removed, and those bundles are imported instead, so every constant keeps a single platform identity.
--
--   The module contains both definitions and the lemmas proved alongside them in the source. They are kept together so the transplant stays faithful and every proof is re-checked by the server.
--
--   Source: Z. Chen, A. Gohari, A. Javanmard, H. Lin, V. Mirrokni, C. Nair, D. P. Woodruff, *A Proof of the Most Informative Boolean Function Conjecture*, arXiv:2609.24931 (2026). Lean development: https://github.com/dpwoodru/general-courtade-kumar-lean (Apache-2.0), module `CKLaneC.RSC2.BB_Top (subtrees t_072)` from release v1.0 (`sources_v3.tar.zst`).
-- source:
--   arXiv:2609.24931; https://github.com/dpwoodru/general-courtade-kumar-lean release v1.0, module CKLaneC.RSC2.BB_Top (subtrees t_072) (browse copy where available: https://github.com/dpwoodru/general-courtade-kumar-lean/blob/04b6fc3f75b10c3c43702a883ddf888b0608a9a0/browse/CKLaneC/RSC2/BB_Top (subtrees t_072).lean)

import Definitions.hex_b1.hex_a6.Def_CK_CKLaneC_RSCell_RegionI
import Definitions.hex_f3.hex_fa.Def_CK_CKLaneC_RSC2_BB_0107
import Definitions.hex_05.hex_b3.Def_CK_CKLaneC_RSC2_BB_0108
import Definitions.hex_a0.hex_1e.Def_CK_CKLaneC_RSC2_BB_0109

/-! RA-stat cover: subtree of the root assembly of CKLaneC.RSC2.BB_Top (split by rsc2tree.py; term verbatim). -/

namespace CKLaneC.RSC2.BB_Top
open CKLaneC.RSCell

theorem t_072 : RegionPosI 6341068275337658368 6917529027641081856 11529215046068469760 13835058055282163712 2305843009213693952 6341068275337658368 :=
  (RegionPosI.split_s 4323455642275676160 (RegionPosI.split_b 6629298651489370112 CKLaneC.RSC2.BB_0107.region CKLaneC.RSC2.BB_0108.region) CKLaneC.RSC2.BB_0109.region)

end CKLaneC.RSC2.BB_Top


