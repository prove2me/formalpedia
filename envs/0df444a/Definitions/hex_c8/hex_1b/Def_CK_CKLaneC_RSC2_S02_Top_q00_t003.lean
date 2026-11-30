-- Prove2me | Definitions.hex_c8.hex_1b.Def_CK_CKLaneC_RSC2_S02_Top_q00_t003
-- name    : CK_CKLaneC_RSC2_S02_Top_q00_t003
-- status  : Definition
-- author  : @tianyipeng
-- created : 2026-10-07T02:33:34.066882+00:00
-- url     : https://prove2.me/theorems/c81bc76c-53d8-4d75-aaad-dcd36c8b6626
-- title:
--   Courtade–Kumar proof module `CKLaneC.RSC2.S02_Top (subtrees t_003)` (transplant)
-- statement:
--   Verbatim transplant of the Lean module `CKLaneC.RSC2.S02_Top (subtrees t_003)` of the machine-checked proof of the general Courtade–Kumar theorem (the most informative Boolean function conjecture), so that the complete proof can be verified on this platform.
--
--   It is the original source with only two mechanical changes. Imports of project modules are redirected to their transplanted bundles `Definitions.Def_CK_*`. Declarations that already exist in earlier platform definition bundles of this mission are removed, and those bundles are imported instead, so every constant keeps a single platform identity.
--
--   The module contains both definitions and the lemmas proved alongside them in the source. They are kept together so the transplant stays faithful and every proof is re-checked by the server.
--
--   Source: Z. Chen, A. Gohari, A. Javanmard, H. Lin, V. Mirrokni, C. Nair, D. P. Woodruff, *A Proof of the Most Informative Boolean Function Conjecture*, arXiv:2609.24931 (2026). Lean development: https://github.com/dpwoodru/general-courtade-kumar-lean (Apache-2.0), module `CKLaneC.RSC2.S02_Top (subtrees t_003)` from release v1.0 (`sources_v3.tar.zst`).
-- source:
--   arXiv:2609.24931; https://github.com/dpwoodru/general-courtade-kumar-lean release v1.0, module CKLaneC.RSC2.S02_Top (subtrees t_003) (browse copy where available: https://github.com/dpwoodru/general-courtade-kumar-lean/blob/04b6fc3f75b10c3c43702a883ddf888b0608a9a0/browse/CKLaneC/RSC2/S02_Top (subtrees t_003).lean)

import Definitions.hex_b1.hex_a6.Def_CK_CKLaneC_RSCell_RegionI
import Definitions.hex_e1.hex_f2.Def_CK_CKLaneC_RSC2_S02_0011
import Definitions.hex_1a.hex_df.Def_CK_CKLaneC_RSC2_S02_0012
import Definitions.hex_aa.hex_17.Def_CK_CKLaneC_RSC2_S02_0013
import Definitions.hex_b7.hex_38.Def_CK_CKLaneC_RSC2_S02_0014
import Definitions.hex_7e.hex_9d.Def_CK_CKLaneC_RSC2_S02_0015
import Definitions.hex_0e.hex_29.Def_CK_CKLaneC_RSC2_S02_0016
import Definitions.hex_56.hex_2a.Def_CK_CKLaneC_RSC2_S02_0017

/-! RA-stat cover: subtree of the root assembly of CKLaneC.RSC2.S02_Top (split by rsc2tree.py; term verbatim). -/

namespace CKLaneC.RSC2.S02_Top
open CKLaneC.RSCell

theorem t_003 : RegionPosI 2251799813685248 3377699720527872 4611686018427387904 9223372036854775808 2305843009213693952 3458764513820540928 :=
  (RegionPosI.split_b 2814749767106560 (RegionPosI.split_s 2882303761517117440 (RegionPosI.split_b 2533274790395904 CKLaneC.RSC2.S02_0011.region CKLaneC.RSC2.S02_0012.region) (RegionPosI.split_b 2533274790395904 CKLaneC.RSC2.S02_0013.region CKLaneC.RSC2.S02_0014.region)) (RegionPosI.split_s 2882303761517117440 (RegionPosI.split_s 2594073385365405696 CKLaneC.RSC2.S02_0015.region CKLaneC.RSC2.S02_0016.region) CKLaneC.RSC2.S02_0017.region))

end CKLaneC.RSC2.S02_Top


