-- Prove2me | Definitions.hex_e7.hex_69.Def_CK_CKLaneC_RSC2_BD_Top_q00_t124
-- name    : CK_CKLaneC_RSC2_BD_Top_q00_t124
-- status  : Definition
-- author  : @tianyipeng
-- created : 2026-10-06T03:33:15.844271+00:00
-- url     : https://prove2.me/theorems/e769a532-a781-4871-b5d8-63a16485771a
-- title:
--   Courtade–Kumar proof module `CKLaneC.RSC2.BD_Top (subtrees t_124)` (transplant)
-- statement:
--   Verbatim transplant of the Lean module `CKLaneC.RSC2.BD_Top (subtrees t_124)` of the machine-checked proof of the general Courtade–Kumar theorem (the most informative Boolean function conjecture), so that the complete proof can be verified on this platform.
--
--   It is the original source with only two mechanical changes. Imports of project modules are redirected to their transplanted bundles `Definitions.Def_CK_*`. Declarations that already exist in earlier platform definition bundles of this mission are removed, and those bundles are imported instead, so every constant keeps a single platform identity.
--
--   The module contains both definitions and the lemmas proved alongside them in the source. They are kept together so the transplant stays faithful and every proof is re-checked by the server.
--
--   Source: Z. Chen, A. Gohari, A. Javanmard, H. Lin, V. Mirrokni, C. Nair, D. P. Woodruff, *A Proof of the Most Informative Boolean Function Conjecture*, arXiv:2609.24931 (2026). Lean development: https://github.com/dpwoodru/general-courtade-kumar-lean (Apache-2.0), module `CKLaneC.RSC2.BD_Top (subtrees t_124)` from release v1.0 (`sources_v3.tar.zst`).
-- source:
--   arXiv:2609.24931; https://github.com/dpwoodru/general-courtade-kumar-lean release v1.0, module CKLaneC.RSC2.BD_Top (subtrees t_124) (browse copy where available: https://github.com/dpwoodru/general-courtade-kumar-lean/blob/04b6fc3f75b10c3c43702a883ddf888b0608a9a0/browse/CKLaneC/RSC2/BD_Top (subtrees t_124).lean)

import Definitions.hex_b1.hex_a6.Def_CK_CKLaneC_RSCell_RegionI
import Definitions.hex_6a.hex_d7.Def_CK_CKLaneC_RSC2_BD_0193
import Definitions.hex_60.hex_e6.Def_CK_CKLaneC_RSC2_BD_0194
import Definitions.hex_db.hex_28.Def_CK_CKLaneC_RSC2_BD_0195
import Definitions.hex_81.hex_4b.Def_CK_CKLaneC_RSC2_BD_0196

/-! RA-stat cover: subtree of the root assembly of CKLaneC.RSC2.BD_Top (split by rsc2tree.py; term verbatim). -/

namespace CKLaneC.RSC2.BD_Top
open CKLaneC.RSCell

theorem t_124 : RegionPosI 8935141660703064064 9223372036854775808 11529215046068469760 12682136550675316736 16429131440647569408 16933534598913064960 :=
  (RegionPosI.split_s 16681333019780317184 (RegionPosI.split_t 12105675798371893248 CKLaneC.RSC2.BD_0193.region CKLaneC.RSC2.BD_0194.region) (RegionPosI.split_t 12105675798371893248 CKLaneC.RSC2.BD_0195.region CKLaneC.RSC2.BD_0196.region))

end CKLaneC.RSC2.BD_Top


