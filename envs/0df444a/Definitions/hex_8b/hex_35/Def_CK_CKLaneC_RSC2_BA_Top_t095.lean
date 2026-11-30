-- Prove2me | Definitions.hex_8b.hex_35.Def_CK_CKLaneC_RSC2_BA_Top_t095
-- name    : CK_CKLaneC_RSC2_BA_Top_t095
-- status  : Definition
-- author  : @tianyipeng
-- created : 2026-10-06T21:57:01.480444+00:00
-- url     : https://prove2.me/theorems/8b35f4d4-82d6-43cb-b4c0-18bacdd89986
-- title:
--   Courtade–Kumar proof module `CKLaneC.RSC2.BA_Top (subtrees t_095)` (transplant)
-- statement:
--   Verbatim transplant of the Lean module `CKLaneC.RSC2.BA_Top (subtrees t_095)` of the machine-checked proof of the general Courtade–Kumar theorem (the most informative Boolean function conjecture), so that the complete proof can be verified on this platform.
--
--   It is the original source with only two mechanical changes. Imports of project modules are redirected to their transplanted bundles `Definitions.Def_CK_*`. Declarations that already exist in earlier platform definition bundles of this mission are removed, and those bundles are imported instead, so every constant keeps a single platform identity.
--
--   The module contains both definitions and the lemmas proved alongside them in the source. They are kept together so the transplant stays faithful and every proof is re-checked by the server.
--
--   Source: Z. Chen, A. Gohari, A. Javanmard, H. Lin, V. Mirrokni, C. Nair, D. P. Woodruff, *A Proof of the Most Informative Boolean Function Conjecture*, arXiv:2609.24931 (2026). Lean development: https://github.com/dpwoodru/general-courtade-kumar-lean (Apache-2.0), module `CKLaneC.RSC2.BA_Top (subtrees t_095)` from release v1.0 (`sources_v3.tar.zst`).
-- source:
--   arXiv:2609.24931; https://github.com/dpwoodru/general-courtade-kumar-lean release v1.0, module CKLaneC.RSC2.BA_Top (subtrees t_095) (browse copy where available: https://github.com/dpwoodru/general-courtade-kumar-lean/blob/04b6fc3f75b10c3c43702a883ddf888b0608a9a0/browse/CKLaneC/RSC2/BA_Top (subtrees t_095).lean)

import Definitions.hex_b1.hex_a6.Def_CK_CKLaneC_RSCell_RegionI
import Definitions.hex_8b.hex_2d.Def_CK_CKLaneC_RSC2_BA_0150
import Definitions.hex_61.hex_63.Def_CK_CKLaneC_RSC2_BA_0151
import Definitions.hex_36.hex_29.Def_CK_CKLaneC_RSC2_BA_0152

/-! RA-stat cover: subtree of the root assembly of CKLaneC.RSC2.BA_Top (split by rsc2tree.py; term verbatim). -/

namespace CKLaneC.RSC2.BA_Top
open CKLaneC.RSCell

theorem t_095 : RegionPosI 3458764513820540928 4035225266123964416 11529215046068469760 13835058055282163712 2305843009213693952 6341068275337658368 :=
  (RegionPosI.split_s 4323455642275676160 (RegionPosI.split_b 3746994889972252672 CKLaneC.RSC2.BA_0150.region CKLaneC.RSC2.BA_0151.region) CKLaneC.RSC2.BA_0152.region)

end CKLaneC.RSC2.BA_Top


