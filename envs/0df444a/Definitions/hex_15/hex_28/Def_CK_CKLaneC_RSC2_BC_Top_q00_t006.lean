-- Prove2me | Definitions.hex_15.hex_28.Def_CK_CKLaneC_RSC2_BC_Top_q00_t006
-- name    : CK_CKLaneC_RSC2_BC_Top_q00_t006
-- status  : Definition
-- author  : @tianyipeng
-- created : 2026-10-06T16:53:35.377985+00:00
-- url     : https://prove2.me/theorems/15286d54-819e-4122-81f3-93e24da9e4f1
-- title:
--   Courtade–Kumar proof module `CKLaneC.RSC2.BC_Top (subtrees t_006)` (transplant)
-- statement:
--   Verbatim transplant of the Lean module `CKLaneC.RSC2.BC_Top (subtrees t_006)` of the machine-checked proof of the general Courtade–Kumar theorem (the most informative Boolean function conjecture), so that the complete proof can be verified on this platform.
--
--   It is the original source with only two mechanical changes. Imports of project modules are redirected to their transplanted bundles `Definitions.Def_CK_*`. Declarations that already exist in earlier platform definition bundles of this mission are removed, and those bundles are imported instead, so every constant keeps a single platform identity.
--
--   The module contains both definitions and the lemmas proved alongside them in the source. They are kept together so the transplant stays faithful and every proof is re-checked by the server.
--
--   Source: Z. Chen, A. Gohari, A. Javanmard, H. Lin, V. Mirrokni, C. Nair, D. P. Woodruff, *A Proof of the Most Informative Boolean Function Conjecture*, arXiv:2609.24931 (2026). Lean development: https://github.com/dpwoodru/general-courtade-kumar-lean (Apache-2.0), module `CKLaneC.RSC2.BC_Top (subtrees t_006)` from release v1.0 (`sources_v3.tar.zst`).
-- source:
--   arXiv:2609.24931; https://github.com/dpwoodru/general-courtade-kumar-lean release v1.0, module CKLaneC.RSC2.BC_Top (subtrees t_006) (browse copy where available: https://github.com/dpwoodru/general-courtade-kumar-lean/blob/04b6fc3f75b10c3c43702a883ddf888b0608a9a0/browse/CKLaneC/RSC2/BC_Top (subtrees t_006).lean)

import Definitions.hex_b1.hex_a6.Def_CK_CKLaneC_RSCell_RegionI
import Definitions.hex_cd.hex_27.Def_CK_CKLaneC_RSC2_BC_0011
import Definitions.hex_8b.hex_16.Def_CK_CKLaneC_RSC2_BC_0012
import Definitions.hex_db.hex_a5.Def_CK_CKLaneC_RSC2_BC_0013

/-! RA-stat cover: subtree of the root assembly of CKLaneC.RSC2.BC_Top (split by rsc2tree.py; term verbatim). -/

namespace CKLaneC.RSC2.BC_Top
open CKLaneC.RSCell

theorem t_006 : RegionPosI 6917529027641081856 7493989779944505344 4611686018427387904 6917529027641081856 2305843009213693952 6341068275337658368 :=
  (RegionPosI.split_s 4323455642275676160 (RegionPosI.split_b 7205759403792793600 CKLaneC.RSC2.BC_0011.region CKLaneC.RSC2.BC_0012.region) CKLaneC.RSC2.BC_0013.region)

end CKLaneC.RSC2.BC_Top


