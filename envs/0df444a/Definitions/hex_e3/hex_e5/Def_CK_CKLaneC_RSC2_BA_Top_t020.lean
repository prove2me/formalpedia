-- Prove2me | Definitions.hex_e3.hex_e5.Def_CK_CKLaneC_RSC2_BA_Top_t020
-- name    : CK_CKLaneC_RSC2_BA_Top_t020
-- status  : Definition
-- author  : @tianyipeng
-- created : 2026-10-07T04:51:41.755452+00:00
-- url     : https://prove2.me/theorems/e3e53312-ee97-4ec2-b81e-e148b3bc8961
-- title:
--   Courtade–Kumar proof module `CKLaneC.RSC2.BA_Top (subtrees t_020)` (transplant)
-- statement:
--   Verbatim transplant of the Lean module `CKLaneC.RSC2.BA_Top (subtrees t_020)` of the machine-checked proof of the general Courtade–Kumar theorem (the most informative Boolean function conjecture), so that the complete proof can be verified on this platform.
--
--   It is the original source with only two mechanical changes. Imports of project modules are redirected to their transplanted bundles `Definitions.Def_CK_*`. Declarations that already exist in earlier platform definition bundles of this mission are removed, and those bundles are imported instead, so every constant keeps a single platform identity.
--
--   The module contains both definitions and the lemmas proved alongside them in the source. They are kept together so the transplant stays faithful and every proof is re-checked by the server.
--
--   Source: Z. Chen, A. Gohari, A. Javanmard, H. Lin, V. Mirrokni, C. Nair, D. P. Woodruff, *A Proof of the Most Informative Boolean Function Conjecture*, arXiv:2609.24931 (2026). Lean development: https://github.com/dpwoodru/general-courtade-kumar-lean (Apache-2.0), module `CKLaneC.RSC2.BA_Top (subtrees t_020)` from release v1.0 (`sources_v3.tar.zst`).
-- source:
--   arXiv:2609.24931; https://github.com/dpwoodru/general-courtade-kumar-lean release v1.0, module CKLaneC.RSC2.BA_Top (subtrees t_020) (browse copy where available: https://github.com/dpwoodru/general-courtade-kumar-lean/blob/04b6fc3f75b10c3c43702a883ddf888b0608a9a0/browse/CKLaneC/RSC2/BA_Top (subtrees t_020).lean)

import Definitions.hex_b1.hex_a6.Def_CK_CKLaneC_RSCell_RegionI
import Definitions.hex_81.hex_d8.Def_CK_CKLaneC_RSC2_BA_0036
import Definitions.hex_8b.hex_3f.Def_CK_CKLaneC_RSC2_BA_0037
import Definitions.hex_57.hex_20.Def_CK_CKLaneC_RSC2_BA_0038
import Definitions.hex_53.hex_35.Def_CK_CKLaneC_RSC2_BA_0039

/-! RA-stat cover: subtree of the root assembly of CKLaneC.RSC2.BA_Top (split by rsc2tree.py; term verbatim). -/

namespace CKLaneC.RSC2.BA_Top
open CKLaneC.RSCell

theorem t_020 : RegionPosI 2882303761517117440 3458764513820540928 6917529027641081856 9223372036854775808 2305843009213693952 6341068275337658368 :=
  (RegionPosI.split_s 4323455642275676160 (RegionPosI.split_b 3170534137668829184 (RegionPosI.split_t 8070450532247928832 CKLaneC.RSC2.BA_0036.region CKLaneC.RSC2.BA_0037.region) CKLaneC.RSC2.BA_0038.region) CKLaneC.RSC2.BA_0039.region)

end CKLaneC.RSC2.BA_Top


