-- Prove2me | Definitions.hex_eb.hex_b0.Def_CK_CKLaneC_RSC2_BD_Top_q00_t076
-- name    : CK_CKLaneC_RSC2_BD_Top_q00_t076
-- status  : Definition
-- author  : @tianyipeng
-- created : 2026-10-06T03:28:43.962423+00:00
-- url     : https://prove2.me/theorems/ebb09899-f6c8-49e4-8fbe-83fa25e6c07e
-- title:
--   Courtade–Kumar proof module `CKLaneC.RSC2.BD_Top (subtrees t_076)` (transplant)
-- statement:
--   Verbatim transplant of the Lean module `CKLaneC.RSC2.BD_Top (subtrees t_076)` of the machine-checked proof of the general Courtade–Kumar theorem (the most informative Boolean function conjecture), so that the complete proof can be verified on this platform.
--
--   It is the original source with only two mechanical changes. Imports of project modules are redirected to their transplanted bundles `Definitions.Def_CK_*`. Declarations that already exist in earlier platform definition bundles of this mission are removed, and those bundles are imported instead, so every constant keeps a single platform identity.
--
--   The module contains both definitions and the lemmas proved alongside them in the source. They are kept together so the transplant stays faithful and every proof is re-checked by the server.
--
--   Source: Z. Chen, A. Gohari, A. Javanmard, H. Lin, V. Mirrokni, C. Nair, D. P. Woodruff, *A Proof of the Most Informative Boolean Function Conjecture*, arXiv:2609.24931 (2026). Lean development: https://github.com/dpwoodru/general-courtade-kumar-lean (Apache-2.0), module `CKLaneC.RSC2.BD_Top (subtrees t_076)` from release v1.0 (`sources_v3.tar.zst`).
-- source:
--   arXiv:2609.24931; https://github.com/dpwoodru/general-courtade-kumar-lean release v1.0, module CKLaneC.RSC2.BD_Top (subtrees t_076) (browse copy where available: https://github.com/dpwoodru/general-courtade-kumar-lean/blob/04b6fc3f75b10c3c43702a883ddf888b0608a9a0/browse/CKLaneC/RSC2/BD_Top (subtrees t_076).lean)

import Definitions.hex_b1.hex_a6.Def_CK_CKLaneC_RSCell_RegionI
import Definitions.hex_1a.hex_1b.Def_CK_CKLaneC_RSC2_BD_0119
import Definitions.hex_d8.hex_70.Def_CK_CKLaneC_RSC2_BD_0120
import Definitions.hex_8b.hex_f6.Def_CK_CKLaneC_RSC2_BD_0121

/-! RA-stat cover: subtree of the root assembly of CKLaneC.RSC2.BD_Top (split by rsc2tree.py; term verbatim). -/

namespace CKLaneC.RSC2.BD_Top
open CKLaneC.RSCell

theorem t_076 : RegionPosI 8070450532247928832 8646911284551352320 9223372036854775808 10376293541461622784 17437937757178560512 17942340915444056064 :=
  (RegionPosI.split_s 17690139336311308288 CKLaneC.RSC2.BD_0119.region (RegionPosI.split_b 8358680908399640576 CKLaneC.RSC2.BD_0120.region CKLaneC.RSC2.BD_0121.region))

end CKLaneC.RSC2.BD_Top


