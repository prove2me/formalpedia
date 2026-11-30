-- Prove2me | Definitions.hex_81.hex_38.Def_CK_CKLaneC_RSC2_BA_Top_t080
-- name    : CK_CKLaneC_RSC2_BA_Top_t080
-- status  : Definition
-- author  : @tianyipeng
-- created : 2026-10-06T12:22:58.605976+00:00
-- url     : https://prove2.me/theorems/8138f3d8-66a9-4375-aaf9-5f55756bf3c2
-- title:
--   Courtade–Kumar proof module `CKLaneC.RSC2.BA_Top (subtrees t_080)` (transplant)
-- statement:
--   Verbatim transplant of the Lean module `CKLaneC.RSC2.BA_Top (subtrees t_080)` of the machine-checked proof of the general Courtade–Kumar theorem (the most informative Boolean function conjecture), so that the complete proof can be verified on this platform.
--
--   It is the original source with only two mechanical changes. Imports of project modules are redirected to their transplanted bundles `Definitions.Def_CK_*`. Declarations that already exist in earlier platform definition bundles of this mission are removed, and those bundles are imported instead, so every constant keeps a single platform identity.
--
--   The module contains both definitions and the lemmas proved alongside them in the source. They are kept together so the transplant stays faithful and every proof is re-checked by the server.
--
--   Source: Z. Chen, A. Gohari, A. Javanmard, H. Lin, V. Mirrokni, C. Nair, D. P. Woodruff, *A Proof of the Most Informative Boolean Function Conjecture*, arXiv:2609.24931 (2026). Lean development: https://github.com/dpwoodru/general-courtade-kumar-lean (Apache-2.0), module `CKLaneC.RSC2.BA_Top (subtrees t_080)` from release v1.0 (`sources_v3.tar.zst`).
-- source:
--   arXiv:2609.24931; https://github.com/dpwoodru/general-courtade-kumar-lean release v1.0, module CKLaneC.RSC2.BA_Top (subtrees t_080) (browse copy where available: https://github.com/dpwoodru/general-courtade-kumar-lean/blob/04b6fc3f75b10c3c43702a883ddf888b0608a9a0/browse/CKLaneC/RSC2/BA_Top (subtrees t_080).lean)

import Definitions.hex_b1.hex_a6.Def_CK_CKLaneC_RSCell_RegionI
import Definitions.hex_74.hex_b2.Def_CK_CKLaneC_RSC2_BA_0129
import Definitions.hex_0d.hex_3a.Def_CK_CKLaneC_RSC2_BA_0130

/-! RA-stat cover: subtree of the root assembly of CKLaneC.RSC2.BA_Top (split by rsc2tree.py; term verbatim). -/

namespace CKLaneC.RSC2.BA_Top
open CKLaneC.RSCell

theorem t_080 : RegionPosI 2305843009213693952 2882303761517117440 16140901064495857664 18446744073709551616 4323455642275676160 6341068275337658368 :=
  (RegionPosI.split_s 5332261958806667264 CKLaneC.RSC2.BA_0129.region CKLaneC.RSC2.BA_0130.region)

end CKLaneC.RSC2.BA_Top


