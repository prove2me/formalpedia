-- Prove2me | Definitions.hex_91.hex_99.Def_CK_CKLaneC_RSC2_BA_Top_t028
-- name    : CK_CKLaneC_RSC2_BA_Top_t028
-- status  : Definition
-- author  : @tianyipeng
-- created : 2026-10-07T01:51:34.525764+00:00
-- url     : https://prove2.me/theorems/9199a151-b91f-45c1-afeb-c853dd916792
-- title:
--   Courtade–Kumar proof module `CKLaneC.RSC2.BA_Top (subtrees t_028)` (transplant)
-- statement:
--   Verbatim transplant of the Lean module `CKLaneC.RSC2.BA_Top (subtrees t_028)` of the machine-checked proof of the general Courtade–Kumar theorem (the most informative Boolean function conjecture), so that the complete proof can be verified on this platform.
--
--   It is the original source with only two mechanical changes. Imports of project modules are redirected to their transplanted bundles `Definitions.Def_CK_*`. Declarations that already exist in earlier platform definition bundles of this mission are removed, and those bundles are imported instead, so every constant keeps a single platform identity.
--
--   The module contains both definitions and the lemmas proved alongside them in the source. They are kept together so the transplant stays faithful and every proof is re-checked by the server.
--
--   Source: Z. Chen, A. Gohari, A. Javanmard, H. Lin, V. Mirrokni, C. Nair, D. P. Woodruff, *A Proof of the Most Informative Boolean Function Conjecture*, arXiv:2609.24931 (2026). Lean development: https://github.com/dpwoodru/general-courtade-kumar-lean (Apache-2.0), module `CKLaneC.RSC2.BA_Top (subtrees t_028)` from release v1.0 (`sources_v3.tar.zst`).
-- source:
--   arXiv:2609.24931; https://github.com/dpwoodru/general-courtade-kumar-lean release v1.0, module CKLaneC.RSC2.BA_Top (subtrees t_028) (browse copy where available: https://github.com/dpwoodru/general-courtade-kumar-lean/blob/04b6fc3f75b10c3c43702a883ddf888b0608a9a0/browse/CKLaneC/RSC2/BA_Top (subtrees t_028).lean)

import Definitions.hex_b1.hex_a6.Def_CK_CKLaneC_RSCell_RegionI
import Definitions.hex_dc.hex_cb.Def_CK_CKLaneC_RSC2_BA_0046
import Definitions.hex_a7.hex_3c.Def_CK_CKLaneC_RSC2_BA_0047
import Definitions.hex_67.hex_36.Def_CK_CKLaneC_RSC2_BA_0048

/-! RA-stat cover: subtree of the root assembly of CKLaneC.RSC2.BA_Top (split by rsc2tree.py; term verbatim). -/

namespace CKLaneC.RSC2.BA_Top
open CKLaneC.RSCell

theorem t_028 : RegionPosI 3458764513820540928 4035225266123964416 0 2305843009213693952 2305843009213693952 6341068275337658368 :=
  (RegionPosI.split_s 4323455642275676160 (RegionPosI.split_b 3746994889972252672 CKLaneC.RSC2.BA_0046.region CKLaneC.RSC2.BA_0047.region) CKLaneC.RSC2.BA_0048.region)

end CKLaneC.RSC2.BA_Top


