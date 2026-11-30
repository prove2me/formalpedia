-- Prove2me | Definitions.hex_93.hex_c9.Def_CK_CKLaneC_RSC2_BD_Top_q00_t018
-- name    : CK_CKLaneC_RSC2_BD_Top_q00_t018
-- status  : Definition
-- author  : @tianyipeng
-- created : 2026-10-06T12:41:58.923873+00:00
-- url     : https://prove2.me/theorems/93c9fcb9-b6a1-4b95-ab5c-061fb96e13b6
-- title:
--   Courtade–Kumar proof module `CKLaneC.RSC2.BD_Top (subtrees t_018)` (transplant)
-- statement:
--   Verbatim transplant of the Lean module `CKLaneC.RSC2.BD_Top (subtrees t_018)` of the machine-checked proof of the general Courtade–Kumar theorem (the most informative Boolean function conjecture), so that the complete proof can be verified on this platform.
--
--   It is the original source with only two mechanical changes. Imports of project modules are redirected to their transplanted bundles `Definitions.Def_CK_*`. Declarations that already exist in earlier platform definition bundles of this mission are removed, and those bundles are imported instead, so every constant keeps a single platform identity.
--
--   The module contains both definitions and the lemmas proved alongside them in the source. They are kept together so the transplant stays faithful and every proof is re-checked by the server.
--
--   Source: Z. Chen, A. Gohari, A. Javanmard, H. Lin, V. Mirrokni, C. Nair, D. P. Woodruff, *A Proof of the Most Informative Boolean Function Conjecture*, arXiv:2609.24931 (2026). Lean development: https://github.com/dpwoodru/general-courtade-kumar-lean (Apache-2.0), module `CKLaneC.RSC2.BD_Top (subtrees t_018)` from release v1.0 (`sources_v3.tar.zst`).
-- source:
--   arXiv:2609.24931; https://github.com/dpwoodru/general-courtade-kumar-lean release v1.0, module CKLaneC.RSC2.BD_Top (subtrees t_018) (browse copy where available: https://github.com/dpwoodru/general-courtade-kumar-lean/blob/04b6fc3f75b10c3c43702a883ddf888b0608a9a0/browse/CKLaneC/RSC2/BD_Top (subtrees t_018).lean)

import Definitions.hex_b1.hex_a6.Def_CK_CKLaneC_RSCell_RegionI
import Definitions.hex_06.hex_bd.Def_CK_CKLaneC_RSC2_BD_0033
import Definitions.hex_5a.hex_a7.Def_CK_CKLaneC_RSC2_BD_0034
import Definitions.hex_c9.hex_7b.Def_CK_CKLaneC_RSC2_BD_0035
import Definitions.hex_f9.hex_6b.Def_CK_CKLaneC_RSC2_BD_0036

/-! RA-stat cover: subtree of the root assembly of CKLaneC.RSC2.BD_Top (split by rsc2tree.py; term verbatim). -/

namespace CKLaneC.RSC2.BD_Top
open CKLaneC.RSCell

theorem t_018 : RegionPosI 8646911284551352320 9223372036854775808 2305843009213693952 4611686018427387904 16429131440647569408 18446744073709551616 :=
  (RegionPosI.split_b 8935141660703064064 (RegionPosI.split_t 3458764513820540928 CKLaneC.RSC2.BD_0033.region CKLaneC.RSC2.BD_0034.region) (RegionPosI.split_t 3458764513820540928 CKLaneC.RSC2.BD_0035.region CKLaneC.RSC2.BD_0036.region))

end CKLaneC.RSC2.BD_Top


