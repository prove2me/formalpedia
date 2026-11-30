-- Prove2me | Definitions.hex_c1.hex_11.Def_CK_CKLaneC_RSC2_BD_Top_q00_t126
-- name    : CK_CKLaneC_RSC2_BD_Top_q00_t126
-- status  : Definition
-- author  : @tianyipeng
-- created : 2026-10-06T05:58:48.115207+00:00
-- url     : https://prove2.me/theorems/c1117bfd-55b4-4325-acc0-391fe006b885
-- title:
--   Courtade–Kumar proof module `CKLaneC.RSC2.BD_Top (subtrees t_126)` (transplant)
-- statement:
--   Verbatim transplant of the Lean module `CKLaneC.RSC2.BD_Top (subtrees t_126)` of the machine-checked proof of the general Courtade–Kumar theorem (the most informative Boolean function conjecture), so that the complete proof can be verified on this platform.
--
--   It is the original source with only two mechanical changes. Imports of project modules are redirected to their transplanted bundles `Definitions.Def_CK_*`. Declarations that already exist in earlier platform definition bundles of this mission are removed, and those bundles are imported instead, so every constant keeps a single platform identity.
--
--   The module contains both definitions and the lemmas proved alongside them in the source. They are kept together so the transplant stays faithful and every proof is re-checked by the server.
--
--   Source: Z. Chen, A. Gohari, A. Javanmard, H. Lin, V. Mirrokni, C. Nair, D. P. Woodruff, *A Proof of the Most Informative Boolean Function Conjecture*, arXiv:2609.24931 (2026). Lean development: https://github.com/dpwoodru/general-courtade-kumar-lean (Apache-2.0), module `CKLaneC.RSC2.BD_Top (subtrees t_126)` from release v1.0 (`sources_v3.tar.zst`).
-- source:
--   arXiv:2609.24931; https://github.com/dpwoodru/general-courtade-kumar-lean release v1.0, module CKLaneC.RSC2.BD_Top (subtrees t_126) (browse copy where available: https://github.com/dpwoodru/general-courtade-kumar-lean/blob/04b6fc3f75b10c3c43702a883ddf888b0608a9a0/browse/CKLaneC/RSC2/BD_Top (subtrees t_126).lean)

import Definitions.hex_b1.hex_a6.Def_CK_CKLaneC_RSCell_RegionI
import Definitions.hex_a9.hex_af.Def_CK_CKLaneC_RSC2_BD_0198
import Definitions.hex_d4.hex_23.Def_CK_CKLaneC_RSC2_BD_0199
import Definitions.hex_f4.hex_77.Def_CK_CKLaneC_RSC2_BD_0200
import Definitions.hex_53.hex_08.Def_CK_CKLaneC_RSC2_BD_0201

/-! RA-stat cover: subtree of the root assembly of CKLaneC.RSC2.BD_Top (split by rsc2tree.py; term verbatim). -/

namespace CKLaneC.RSC2.BD_Top
open CKLaneC.RSCell

theorem t_126 : RegionPosI 8935141660703064064 9223372036854775808 12682136550675316736 13835058055282163712 16429131440647569408 17437937757178560512 :=
  (RegionPosI.split_s 16933534598913064960 (RegionPosI.split_s 16681333019780317184 CKLaneC.RSC2.BD_0198.region (RegionPosI.split_t 13258597302978740224 CKLaneC.RSC2.BD_0199.region CKLaneC.RSC2.BD_0200.region)) CKLaneC.RSC2.BD_0201.region)

end CKLaneC.RSC2.BD_Top


