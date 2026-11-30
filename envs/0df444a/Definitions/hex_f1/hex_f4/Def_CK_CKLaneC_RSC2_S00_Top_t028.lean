-- Prove2me | Definitions.hex_f1.hex_f4.Def_CK_CKLaneC_RSC2_S00_Top_t028
-- name    : CK_CKLaneC_RSC2_S00_Top_t028
-- status  : Definition
-- author  : @tianyipeng
-- created : 2026-10-09T07:08:21.287954+00:00
-- url     : https://prove2.me/theorems/f1f41ef0-be30-4fe9-b713-de183b501090
-- title:
--   Courtade–Kumar proof module `CKLaneC.RSC2.S00_Top (subtrees t_028)` (transplant)
-- statement:
--   Verbatim transplant of the Lean module `CKLaneC.RSC2.S00_Top (subtrees t_028)` of the machine-checked proof of the general Courtade–Kumar theorem (the most informative Boolean function conjecture), so that the complete proof can be verified on this platform.
--
--   It is the original source with only two mechanical changes. Imports of project modules are redirected to their transplanted bundles `Definitions.Def_CK_*`. Declarations that already exist in earlier platform definition bundles of this mission are removed, and those bundles are imported instead, so every constant keeps a single platform identity.
--
--   The module contains both definitions and the lemmas proved alongside them in the source. They are kept together so the transplant stays faithful and every proof is re-checked by the server.
--
--   Source: Z. Chen, A. Gohari, A. Javanmard, H. Lin, V. Mirrokni, C. Nair, D. P. Woodruff, *A Proof of the Most Informative Boolean Function Conjecture*, arXiv:2609.24931 (2026). Lean development: https://github.com/dpwoodru/general-courtade-kumar-lean (Apache-2.0), module `CKLaneC.RSC2.S00_Top (subtrees t_028)` from release v1.0 (`sources_v3.tar.zst`).
-- source:
--   arXiv:2609.24931; https://github.com/dpwoodru/general-courtade-kumar-lean release v1.0, module CKLaneC.RSC2.S00_Top (subtrees t_028) (browse copy where available: https://github.com/dpwoodru/general-courtade-kumar-lean/blob/04b6fc3f75b10c3c43702a883ddf888b0608a9a0/browse/CKLaneC/RSC2/S00_Top (subtrees t_028).lean)

import Definitions.hex_b1.hex_a6.Def_CK_CKLaneC_RSCell_RegionI
import Definitions.hex_00.hex_17.Def_CK_CKLaneC_RSC2_S00_0092
import Definitions.hex_3e.hex_94.Def_CK_CKLaneC_RSC2_S00_0093
import Definitions.hex_0e.hex_1d.Def_CK_CKLaneC_RSC2_S00_0094
import Definitions.hex_13.hex_0b.Def_CK_CKLaneC_RSC2_S00_0095
import Definitions.hex_89.hex_2a.Def_CK_CKLaneC_RSC2_S00_0096
import Definitions.hex_69.hex_74.Def_CK_CKLaneC_RSC2_S00_0097

/-! RA-stat cover: subtree of the root assembly of CKLaneC.RSC2.S00_Top (split by rsc2tree.py; term verbatim). -/

namespace CKLaneC.RSC2.S00_Top
open CKLaneC.RSCell

theorem t_028 : RegionPosI 844424930131968 1125899906842624 9223372036854775808 13835058055282163712 6917529027641081856 9223372036854775808 :=
  (RegionPosI.split_b 985162418487296 (RegionPosI.split_s 8070450532247928832 (RegionPosI.split_b 914793674309632 CKLaneC.RSC2.S00_0092.region CKLaneC.RSC2.S00_0093.region) (RegionPosI.split_b 914793674309632 CKLaneC.RSC2.S00_0094.region CKLaneC.RSC2.S00_0095.region)) (RegionPosI.split_s 8070450532247928832 CKLaneC.RSC2.S00_0096.region CKLaneC.RSC2.S00_0097.region))

end CKLaneC.RSC2.S00_Top


