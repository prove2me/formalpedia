-- Prove2me | Definitions.hex_08.hex_56.Def_CK_CKLaneC_RSC2_BD_Top_q00_t114
-- name    : CK_CKLaneC_RSC2_BD_Top_q00_t114
-- status  : Definition
-- author  : @tianyipeng
-- created : 2026-10-06T03:42:43.440981+00:00
-- url     : https://prove2.me/theorems/0856e2be-8c0d-4b89-960f-fcf91c3d7e24
-- title:
--   Courtade–Kumar proof module `CKLaneC.RSC2.BD_Top (subtrees t_114)` (transplant)
-- statement:
--   Verbatim transplant of the Lean module `CKLaneC.RSC2.BD_Top (subtrees t_114)` of the machine-checked proof of the general Courtade–Kumar theorem (the most informative Boolean function conjecture), so that the complete proof can be verified on this platform.
--
--   It is the original source with only two mechanical changes. Imports of project modules are redirected to their transplanted bundles `Definitions.Def_CK_*`. Declarations that already exist in earlier platform definition bundles of this mission are removed, and those bundles are imported instead, so every constant keeps a single platform identity.
--
--   The module contains both definitions and the lemmas proved alongside them in the source. They are kept together so the transplant stays faithful and every proof is re-checked by the server.
--
--   Source: Z. Chen, A. Gohari, A. Javanmard, H. Lin, V. Mirrokni, C. Nair, D. P. Woodruff, *A Proof of the Most Informative Boolean Function Conjecture*, arXiv:2609.24931 (2026). Lean development: https://github.com/dpwoodru/general-courtade-kumar-lean (Apache-2.0), module `CKLaneC.RSC2.BD_Top (subtrees t_114)` from release v1.0 (`sources_v3.tar.zst`).
-- source:
--   arXiv:2609.24931; https://github.com/dpwoodru/general-courtade-kumar-lean release v1.0, module CKLaneC.RSC2.BD_Top (subtrees t_114) (browse copy where available: https://github.com/dpwoodru/general-courtade-kumar-lean/blob/04b6fc3f75b10c3c43702a883ddf888b0608a9a0/browse/CKLaneC/RSC2/BD_Top (subtrees t_114).lean)

import Definitions.hex_b1.hex_a6.Def_CK_CKLaneC_RSCell_RegionI
import Definitions.hex_72.hex_76.Def_CK_CKLaneC_RSC2_BD_0180
import Definitions.hex_13.hex_08.Def_CK_CKLaneC_RSC2_BD_0181
import Definitions.hex_72.hex_9d.Def_CK_CKLaneC_RSC2_BD_0182
import Definitions.hex_8c.hex_15.Def_CK_CKLaneC_RSC2_BD_0183

/-! RA-stat cover: subtree of the root assembly of CKLaneC.RSC2.BD_Top (split by rsc2tree.py; term verbatim). -/

namespace CKLaneC.RSC2.BD_Top
open CKLaneC.RSCell

theorem t_114 : RegionPosI 8646911284551352320 9223372036854775808 12682136550675316736 13835058055282163712 15924728282382073856 16429131440647569408 :=
  (RegionPosI.split_b 8935141660703064064 CKLaneC.RSC2.BD_0180.region (RegionPosI.split_s 16176929861514821632 CKLaneC.RSC2.BD_0181.region (RegionPosI.split_t 13258597302978740224 CKLaneC.RSC2.BD_0182.region CKLaneC.RSC2.BD_0183.region)))

end CKLaneC.RSC2.BD_Top


