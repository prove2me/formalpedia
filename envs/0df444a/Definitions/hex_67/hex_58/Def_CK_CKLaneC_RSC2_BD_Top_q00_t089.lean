-- Prove2me | Definitions.hex_67.hex_58.Def_CK_CKLaneC_RSC2_BD_Top_q00_t089
-- name    : CK_CKLaneC_RSC2_BD_Top_q00_t089
-- status  : Definition
-- author  : @tianyipeng
-- created : 2026-10-06T09:04:04.597689+00:00
-- url     : https://prove2.me/theorems/67584a6c-8a4a-4585-bfb4-a0960c29dfb5
-- title:
--   Courtade–Kumar proof module `CKLaneC.RSC2.BD_Top (subtrees t_089)` (transplant)
-- statement:
--   Verbatim transplant of the Lean module `CKLaneC.RSC2.BD_Top (subtrees t_089)` of the machine-checked proof of the general Courtade–Kumar theorem (the most informative Boolean function conjecture), so that the complete proof can be verified on this platform.
--
--   It is the original source with only two mechanical changes. Imports of project modules are redirected to their transplanted bundles `Definitions.Def_CK_*`. Declarations that already exist in earlier platform definition bundles of this mission are removed, and those bundles are imported instead, so every constant keeps a single platform identity.
--
--   The module contains both definitions and the lemmas proved alongside them in the source. They are kept together so the transplant stays faithful and every proof is re-checked by the server.
--
--   Source: Z. Chen, A. Gohari, A. Javanmard, H. Lin, V. Mirrokni, C. Nair, D. P. Woodruff, *A Proof of the Most Informative Boolean Function Conjecture*, arXiv:2609.24931 (2026). Lean development: https://github.com/dpwoodru/general-courtade-kumar-lean (Apache-2.0), module `CKLaneC.RSC2.BD_Top (subtrees t_089)` from release v1.0 (`sources_v3.tar.zst`).
-- source:
--   arXiv:2609.24931; https://github.com/dpwoodru/general-courtade-kumar-lean release v1.0, module CKLaneC.RSC2.BD_Top (subtrees t_089) (browse copy where available: https://github.com/dpwoodru/general-courtade-kumar-lean/blob/04b6fc3f75b10c3c43702a883ddf888b0608a9a0/browse/CKLaneC/RSC2/BD_Top (subtrees t_089).lean)

import Definitions.hex_b1.hex_a6.Def_CK_CKLaneC_RSCell_RegionI
import Definitions.hex_9c.hex_a0.Def_CK_CKLaneC_RSC2_BD_0138
import Definitions.hex_62.hex_05.Def_CK_CKLaneC_RSC2_BD_0139
import Definitions.hex_46.hex_9c.Def_CK_CKLaneC_RSC2_BD_0140
import Definitions.hex_ba.hex_33.Def_CK_CKLaneC_RSC2_BD_0141

/-! RA-stat cover: subtree of the root assembly of CKLaneC.RSC2.BD_Top (split by rsc2tree.py; term verbatim). -/

namespace CKLaneC.RSC2.BD_Top
open CKLaneC.RSCell

theorem t_089 : RegionPosI 8646911284551352320 9223372036854775808 9223372036854775808 11529215046068469760 14411518807585587200 15420325124116578304 :=
  (RegionPosI.split_t 10376293541461622784 (RegionPosI.split_s 14915921965851082752 CKLaneC.RSC2.BD_0138.region CKLaneC.RSC2.BD_0139.region) (RegionPosI.split_s 14915921965851082752 CKLaneC.RSC2.BD_0140.region CKLaneC.RSC2.BD_0141.region))

end CKLaneC.RSC2.BD_Top


