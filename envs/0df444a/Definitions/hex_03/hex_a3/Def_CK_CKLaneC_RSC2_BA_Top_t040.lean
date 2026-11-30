-- Prove2me | Definitions.hex_03.hex_a3.Def_CK_CKLaneC_RSC2_BA_Top_t040
-- name    : CK_CKLaneC_RSC2_BA_Top_t040
-- status  : Definition
-- author  : @tianyipeng
-- created : 2026-10-07T01:30:16.113114+00:00
-- url     : https://prove2.me/theorems/03a36f89-7519-48cf-b31c-dc16de306bf9
-- title:
--   Courtade–Kumar proof module `CKLaneC.RSC2.BA_Top (subtrees t_040)` (transplant)
-- statement:
--   Verbatim transplant of the Lean module `CKLaneC.RSC2.BA_Top (subtrees t_040)` of the machine-checked proof of the general Courtade–Kumar theorem (the most informative Boolean function conjecture), so that the complete proof can be verified on this platform.
--
--   It is the original source with only two mechanical changes. Imports of project modules are redirected to their transplanted bundles `Definitions.Def_CK_*`. Declarations that already exist in earlier platform definition bundles of this mission are removed, and those bundles are imported instead, so every constant keeps a single platform identity.
--
--   The module contains both definitions and the lemmas proved alongside them in the source. They are kept together so the transplant stays faithful and every proof is re-checked by the server.
--
--   Source: Z. Chen, A. Gohari, A. Javanmard, H. Lin, V. Mirrokni, C. Nair, D. P. Woodruff, *A Proof of the Most Informative Boolean Function Conjecture*, arXiv:2609.24931 (2026). Lean development: https://github.com/dpwoodru/general-courtade-kumar-lean (Apache-2.0), module `CKLaneC.RSC2.BA_Top (subtrees t_040)` from release v1.0 (`sources_v3.tar.zst`).
-- source:
--   arXiv:2609.24931; https://github.com/dpwoodru/general-courtade-kumar-lean release v1.0, module CKLaneC.RSC2.BA_Top (subtrees t_040) (browse copy where available: https://github.com/dpwoodru/general-courtade-kumar-lean/blob/04b6fc3f75b10c3c43702a883ddf888b0608a9a0/browse/CKLaneC/RSC2/BA_Top (subtrees t_040).lean)

import Definitions.hex_b1.hex_a6.Def_CK_CKLaneC_RSCell_RegionI
import Definitions.hex_5e.hex_02.Def_CK_CKLaneC_RSC2_BA_0066
import Definitions.hex_9a.hex_0e.Def_CK_CKLaneC_RSC2_BA_0067
import Definitions.hex_1c.hex_3d.Def_CK_CKLaneC_RSC2_BA_0068

/-! RA-stat cover: subtree of the root assembly of CKLaneC.RSC2.BA_Top (split by rsc2tree.py; term verbatim). -/

namespace CKLaneC.RSC2.BA_Top
open CKLaneC.RSCell

theorem t_040 : RegionPosI 4035225266123964416 4611686018427387904 4611686018427387904 6917529027641081856 2305843009213693952 6341068275337658368 :=
  (RegionPosI.split_s 4323455642275676160 (RegionPosI.split_b 4323455642275676160 CKLaneC.RSC2.BA_0066.region CKLaneC.RSC2.BA_0067.region) CKLaneC.RSC2.BA_0068.region)

end CKLaneC.RSC2.BA_Top


