-- Prove2me | Definitions.hex_d5.hex_a3.Def_CK_CKLaneC_RSC2_BB_Top_t080
-- name    : CK_CKLaneC_RSC2_BB_Top_t080
-- status  : Definition
-- author  : @tianyipeng
-- created : 2026-10-06T18:59:12.328615+00:00
-- url     : https://prove2.me/theorems/d5a32e0d-1ceb-481f-822a-51050afb54c9
-- title:
--   Courtade–Kumar proof module `CKLaneC.RSC2.BB_Top (subtrees t_080)` (transplant)
-- statement:
--   Verbatim transplant of the Lean module `CKLaneC.RSC2.BB_Top (subtrees t_080)` of the machine-checked proof of the general Courtade–Kumar theorem (the most informative Boolean function conjecture), so that the complete proof can be verified on this platform.
--
--   It is the original source with only two mechanical changes. Imports of project modules are redirected to their transplanted bundles `Definitions.Def_CK_*`. Declarations that already exist in earlier platform definition bundles of this mission are removed, and those bundles are imported instead, so every constant keeps a single platform identity.
--
--   The module contains both definitions and the lemmas proved alongside them in the source. They are kept together so the transplant stays faithful and every proof is re-checked by the server.
--
--   Source: Z. Chen, A. Gohari, A. Javanmard, H. Lin, V. Mirrokni, C. Nair, D. P. Woodruff, *A Proof of the Most Informative Boolean Function Conjecture*, arXiv:2609.24931 (2026). Lean development: https://github.com/dpwoodru/general-courtade-kumar-lean (Apache-2.0), module `CKLaneC.RSC2.BB_Top (subtrees t_080)` from release v1.0 (`sources_v3.tar.zst`).
-- source:
--   arXiv:2609.24931; https://github.com/dpwoodru/general-courtade-kumar-lean release v1.0, module CKLaneC.RSC2.BB_Top (subtrees t_080) (browse copy where available: https://github.com/dpwoodru/general-courtade-kumar-lean/blob/04b6fc3f75b10c3c43702a883ddf888b0608a9a0/browse/CKLaneC/RSC2/BB_Top (subtrees t_080).lean)

import Definitions.hex_b1.hex_a6.Def_CK_CKLaneC_RSCell_RegionI
import Definitions.hex_4c.hex_79.Def_CK_CKLaneC_RSC2_BB_0118
import Definitions.hex_48.hex_5e.Def_CK_CKLaneC_RSC2_BB_0119
import Definitions.hex_b6.hex_e5.Def_CK_CKLaneC_RSC2_BB_0120

/-! RA-stat cover: subtree of the root assembly of CKLaneC.RSC2.BB_Top (split by rsc2tree.py; term verbatim). -/

namespace CKLaneC.RSC2.BB_Top
open CKLaneC.RSCell

theorem t_080 : RegionPosI 6341068275337658368 6917529027641081856 13835058055282163712 16140901064495857664 2305843009213693952 6341068275337658368 :=
  (RegionPosI.split_s 4323455642275676160 (RegionPosI.split_b 6629298651489370112 CKLaneC.RSC2.BB_0118.region CKLaneC.RSC2.BB_0119.region) CKLaneC.RSC2.BB_0120.region)

end CKLaneC.RSC2.BB_Top


