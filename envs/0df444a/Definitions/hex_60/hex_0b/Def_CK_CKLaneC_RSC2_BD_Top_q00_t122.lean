-- Prove2me | Definitions.hex_60.hex_0b.Def_CK_CKLaneC_RSC2_BD_Top_q00_t122
-- name    : CK_CKLaneC_RSC2_BD_Top_q00_t122
-- status  : Definition
-- author  : @tianyipeng
-- created : 2026-10-06T07:11:58.659073+00:00
-- url     : https://prove2.me/theorems/600b0fa7-c569-41bf-8c48-db1441755229
-- title:
--   Courtade–Kumar proof module `CKLaneC.RSC2.BD_Top (subtrees t_122)` (transplant)
-- statement:
--   Verbatim transplant of the Lean module `CKLaneC.RSC2.BD_Top (subtrees t_122)` of the machine-checked proof of the general Courtade–Kumar theorem (the most informative Boolean function conjecture), so that the complete proof can be verified on this platform.
--
--   It is the original source with only two mechanical changes. Imports of project modules are redirected to their transplanted bundles `Definitions.Def_CK_*`. Declarations that already exist in earlier platform definition bundles of this mission are removed, and those bundles are imported instead, so every constant keeps a single platform identity.
--
--   The module contains both definitions and the lemmas proved alongside them in the source. They are kept together so the transplant stays faithful and every proof is re-checked by the server.
--
--   Source: Z. Chen, A. Gohari, A. Javanmard, H. Lin, V. Mirrokni, C. Nair, D. P. Woodruff, *A Proof of the Most Informative Boolean Function Conjecture*, arXiv:2609.24931 (2026). Lean development: https://github.com/dpwoodru/general-courtade-kumar-lean (Apache-2.0), module `CKLaneC.RSC2.BD_Top (subtrees t_122)` from release v1.0 (`sources_v3.tar.zst`).
-- source:
--   arXiv:2609.24931; https://github.com/dpwoodru/general-courtade-kumar-lean release v1.0, module CKLaneC.RSC2.BD_Top (subtrees t_122) (browse copy where available: https://github.com/dpwoodru/general-courtade-kumar-lean/blob/04b6fc3f75b10c3c43702a883ddf888b0608a9a0/browse/CKLaneC/RSC2/BD_Top (subtrees t_122).lean)

import Definitions.hex_b1.hex_a6.Def_CK_CKLaneC_RSCell_RegionI
import Definitions.hex_37.hex_6d.Def_CK_CKLaneC_RSC2_BD_0190
import Definitions.hex_b4.hex_b2.Def_CK_CKLaneC_RSC2_BD_0191
import Definitions.hex_60.hex_c3.Def_CK_CKLaneC_RSC2_BD_0192

/-! RA-stat cover: subtree of the root assembly of CKLaneC.RSC2.BD_Top (split by rsc2tree.py; term verbatim). -/

namespace CKLaneC.RSC2.BD_Top
open CKLaneC.RSCell

theorem t_122 : RegionPosI 8646911284551352320 8935141660703064064 12682136550675316736 13835058055282163712 16429131440647569408 18446744073709551616 :=
  (RegionPosI.split_s 17437937757178560512 (RegionPosI.split_s 16933534598913064960 CKLaneC.RSC2.BD_0190.region CKLaneC.RSC2.BD_0191.region) CKLaneC.RSC2.BD_0192.region)

end CKLaneC.RSC2.BD_Top


