-- Prove2me | Definitions.hex_d2.hex_87.Def_CK_CKLaneC_RSC2_S00_Top_t004_t001
-- name    : CK_CKLaneC_RSC2_S00_Top_t004_t001
-- status  : Definition
-- author  : @tianyipeng
-- created : 2026-10-09T03:51:00.260372+00:00
-- url     : https://prove2.me/theorems/d28727e8-e7ab-4a8e-9d76-27419a900957
-- title:
--   Courtade–Kumar proof module `CKLaneC.RSC2.S00_Top (subtrees t_004_001)` (transplant)
-- statement:
--   Verbatim transplant of the Lean module `CKLaneC.RSC2.S00_Top (subtrees t_004_001)` of the machine-checked proof of the general Courtade–Kumar theorem (the most informative Boolean function conjecture), so that the complete proof can be verified on this platform.
--
--   It is the original source with only two mechanical changes. Imports of project modules are redirected to their transplanted bundles `Definitions.Def_CK_*`. Declarations that already exist in earlier platform definition bundles of this mission are removed, and those bundles are imported instead, so every constant keeps a single platform identity.
--
--   The module contains both definitions and the lemmas proved alongside them in the source. They are kept together so the transplant stays faithful and every proof is re-checked by the server.
--
--   Source: Z. Chen, A. Gohari, A. Javanmard, H. Lin, V. Mirrokni, C. Nair, D. P. Woodruff, *A Proof of the Most Informative Boolean Function Conjecture*, arXiv:2609.24931 (2026). Lean development: https://github.com/dpwoodru/general-courtade-kumar-lean (Apache-2.0), module `CKLaneC.RSC2.S00_Top (subtrees t_004_001)` from release v1.0 (`sources_v3.tar.zst`).
-- source:
--   arXiv:2609.24931; https://github.com/dpwoodru/general-courtade-kumar-lean release v1.0, module CKLaneC.RSC2.S00_Top (subtrees t_004_001) (browse copy where available: https://github.com/dpwoodru/general-courtade-kumar-lean/blob/04b6fc3f75b10c3c43702a883ddf888b0608a9a0/browse/CKLaneC/RSC2/S00_Top (subtrees t_004_001).lean)

import Definitions.hex_b1.hex_a6.Def_CK_CKLaneC_RSCell_RegionI
import Definitions.hex_22.hex_5c.Def_CK_CKLaneC_RSC2_S00_0024
import Definitions.hex_04.hex_b2.Def_CK_CKLaneC_RSC2_S00_0025

/-! RA-stat cover: subtree of the root assembly of CKLaneC.RSC2.S00_Top (split by rsc2tree.py; term verbatim). -/

namespace CKLaneC.RSC2.S00_Top
open CKLaneC.RSCell

theorem t_004_001 : RegionPosI 985162418487296 1125899906842624 13835058055282163712 18446744073709551616 2305843009213693952 2882303761517117440 :=
  (RegionPosI.split_s 2594073385365405696 CKLaneC.RSC2.S00_0024.region CKLaneC.RSC2.S00_0025.region)

end CKLaneC.RSC2.S00_Top


