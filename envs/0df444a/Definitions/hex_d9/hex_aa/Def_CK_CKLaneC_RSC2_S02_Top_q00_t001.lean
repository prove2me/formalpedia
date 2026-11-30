-- Prove2me | Definitions.hex_d9.hex_aa.Def_CK_CKLaneC_RSC2_S02_Top_q00_t001
-- name    : CK_CKLaneC_RSC2_S02_Top_q00_t001
-- status  : Definition
-- author  : @tianyipeng
-- created : 2026-10-06T23:44:13.498517+00:00
-- url     : https://prove2.me/theorems/d9aa937c-0a93-41e7-9710-d7c026d59aba
-- title:
--   Courtade–Kumar proof module `CKLaneC.RSC2.S02_Top (subtrees t_001)` (transplant)
-- statement:
--   Verbatim transplant of the Lean module `CKLaneC.RSC2.S02_Top (subtrees t_001)` of the machine-checked proof of the general Courtade–Kumar theorem (the most informative Boolean function conjecture), so that the complete proof can be verified on this platform.
--
--   It is the original source with only two mechanical changes. Imports of project modules are redirected to their transplanted bundles `Definitions.Def_CK_*`. Declarations that already exist in earlier platform definition bundles of this mission are removed, and those bundles are imported instead, so every constant keeps a single platform identity.
--
--   The module contains both definitions and the lemmas proved alongside them in the source. They are kept together so the transplant stays faithful and every proof is re-checked by the server.
--
--   Source: Z. Chen, A. Gohari, A. Javanmard, H. Lin, V. Mirrokni, C. Nair, D. P. Woodruff, *A Proof of the Most Informative Boolean Function Conjecture*, arXiv:2609.24931 (2026). Lean development: https://github.com/dpwoodru/general-courtade-kumar-lean (Apache-2.0), module `CKLaneC.RSC2.S02_Top (subtrees t_001)` from release v1.0 (`sources_v3.tar.zst`).
-- source:
--   arXiv:2609.24931; https://github.com/dpwoodru/general-courtade-kumar-lean release v1.0, module CKLaneC.RSC2.S02_Top (subtrees t_001) (browse copy where available: https://github.com/dpwoodru/general-courtade-kumar-lean/blob/04b6fc3f75b10c3c43702a883ddf888b0608a9a0/browse/CKLaneC/RSC2/S02_Top (subtrees t_001).lean)

import Definitions.hex_b1.hex_a6.Def_CK_CKLaneC_RSCell_RegionI
import Definitions.hex_02.hex_e6.Def_CK_CKLaneC_RSC2_S02_0007
import Definitions.hex_9a.hex_7b.Def_CK_CKLaneC_RSC2_S02_0008
import Definitions.hex_15.hex_a6.Def_CK_CKLaneC_RSC2_S02_0009
import Definitions.hex_f1.hex_14.Def_CK_CKLaneC_RSC2_S02_0010

/-! RA-stat cover: subtree of the root assembly of CKLaneC.RSC2.S02_Top (split by rsc2tree.py; term verbatim). -/

namespace CKLaneC.RSC2.S02_Top
open CKLaneC.RSCell

theorem t_001 : RegionPosI 3377699720527872 4503599627370496 0 4611686018427387904 2305843009213693952 3458764513820540928 :=
  (RegionPosI.split_s 2882303761517117440 (RegionPosI.split_b 3940649673949184 CKLaneC.RSC2.S02_0007.region CKLaneC.RSC2.S02_0008.region) (RegionPosI.split_b 3940649673949184 CKLaneC.RSC2.S02_0009.region CKLaneC.RSC2.S02_0010.region))

end CKLaneC.RSC2.S02_Top


