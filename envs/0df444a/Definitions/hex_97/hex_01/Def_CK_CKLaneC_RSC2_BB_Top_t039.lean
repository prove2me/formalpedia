-- Prove2me | Definitions.hex_97.hex_01.Def_CK_CKLaneC_RSC2_BB_Top_t039
-- name    : CK_CKLaneC_RSC2_BB_Top_t039
-- status  : Definition
-- author  : @tianyipeng
-- created : 2026-10-09T12:47:25.294974+00:00
-- url     : https://prove2.me/theorems/9701a8bf-4f12-4713-b29d-c684b5691ea1
-- title:
--   Courtade–Kumar proof module `CKLaneC.RSC2.BB_Top (subtrees t_039)` (transplant)
-- statement:
--   Verbatim transplant of the Lean module `CKLaneC.RSC2.BB_Top (subtrees t_039)` of the machine-checked proof of the general Courtade–Kumar theorem (the most informative Boolean function conjecture), so that the complete proof can be verified on this platform.
--
--   It is the original source with only two mechanical changes. Imports of project modules are redirected to their transplanted bundles `Definitions.Def_CK_*`. Declarations that already exist in earlier platform definition bundles of this mission are removed, and those bundles are imported instead, so every constant keeps a single platform identity.
--
--   The module contains both definitions and the lemmas proved alongside them in the source. They are kept together so the transplant stays faithful and every proof is re-checked by the server.
--
--   Source: Z. Chen, A. Gohari, A. Javanmard, H. Lin, V. Mirrokni, C. Nair, D. P. Woodruff, *A Proof of the Most Informative Boolean Function Conjecture*, arXiv:2609.24931 (2026). Lean development: https://github.com/dpwoodru/general-courtade-kumar-lean (Apache-2.0), module `CKLaneC.RSC2.BB_Top (subtrees t_039)` from release v1.0 (`sources_v3.tar.zst`).
-- source:
--   arXiv:2609.24931; https://github.com/dpwoodru/general-courtade-kumar-lean release v1.0, module CKLaneC.RSC2.BB_Top (subtrees t_039) (browse copy where available: https://github.com/dpwoodru/general-courtade-kumar-lean/blob/04b6fc3f75b10c3c43702a883ddf888b0608a9a0/browse/CKLaneC/RSC2/BB_Top (subtrees t_039).lean)

import Definitions.hex_b1.hex_a6.Def_CK_CKLaneC_RSCell_RegionI
import Definitions.hex_90.hex_0f.Def_CK_CKLaneC_RSC2_BB_0056
import Definitions.hex_a6.hex_30.Def_CK_CKLaneC_RSC2_BB_0057
import Definitions.hex_db.hex_46.Def_CK_CKLaneC_RSC2_BB_0058

/-! RA-stat cover: subtree of the root assembly of CKLaneC.RSC2.BB_Top (split by rsc2tree.py; term verbatim). -/

namespace CKLaneC.RSC2.BB_Top
open CKLaneC.RSCell

theorem t_039 : RegionPosI 4611686018427387904 5764607523034234880 0 4611686018427387904 10376293541461622784 18446744073709551616 :=
  (RegionPosI.split_s 14411518807585587200 CKLaneC.RSC2.BB_0056.region (RegionPosI.split_s 16429131440647569408 CKLaneC.RSC2.BB_0057.region CKLaneC.RSC2.BB_0058.region))

end CKLaneC.RSC2.BB_Top


