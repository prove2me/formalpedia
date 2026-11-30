-- Prove2me | Definitions.hex_12.hex_22.Def_CK_CKLaneC_RSC2_S04_Top_q00_t041
-- name    : CK_CKLaneC_RSC2_S04_Top_q00_t041
-- status  : Definition
-- author  : @tianyipeng
-- created : 2026-10-06T03:02:01.59985+00:00
-- url     : https://prove2.me/theorems/1222b0c5-8b28-481c-ae76-407395d47059
-- title:
--   Courtade–Kumar proof module `CKLaneC.RSC2.S04_Top (subtrees t_041)` (transplant)
-- statement:
--   Verbatim transplant of the Lean module `CKLaneC.RSC2.S04_Top (subtrees t_041)` of the machine-checked proof of the general Courtade–Kumar theorem (the most informative Boolean function conjecture), so that the complete proof can be verified on this platform.
--
--   It is the original source with only two mechanical changes. Imports of project modules are redirected to their transplanted bundles `Definitions.Def_CK_*`. Declarations that already exist in earlier platform definition bundles of this mission are removed, and those bundles are imported instead, so every constant keeps a single platform identity.
--
--   The module contains both definitions and the lemmas proved alongside them in the source. They are kept together so the transplant stays faithful and every proof is re-checked by the server.
--
--   Source: Z. Chen, A. Gohari, A. Javanmard, H. Lin, V. Mirrokni, C. Nair, D. P. Woodruff, *A Proof of the Most Informative Boolean Function Conjecture*, arXiv:2609.24931 (2026). Lean development: https://github.com/dpwoodru/general-courtade-kumar-lean (Apache-2.0), module `CKLaneC.RSC2.S04_Top (subtrees t_041)` from release v1.0 (`sources_v3.tar.zst`).
-- source:
--   arXiv:2609.24931; https://github.com/dpwoodru/general-courtade-kumar-lean release v1.0, module CKLaneC.RSC2.S04_Top (subtrees t_041) (browse copy where available: https://github.com/dpwoodru/general-courtade-kumar-lean/blob/04b6fc3f75b10c3c43702a883ddf888b0608a9a0/browse/CKLaneC/RSC2/S04_Top (subtrees t_041).lean)

import Definitions.hex_b1.hex_a6.Def_CK_CKLaneC_RSCell_RegionI
import Definitions.hex_79.hex_d9.Def_CK_CKLaneC_RSC2_S04_0136
import Definitions.hex_f1.hex_2b.Def_CK_CKLaneC_RSC2_S04_0137
import Definitions.hex_42.hex_a1.Def_CK_CKLaneC_RSC2_S04_0138
import Definitions.hex_70.hex_16.Def_CK_CKLaneC_RSC2_S04_0139

/-! RA-stat cover: subtree of the root assembly of CKLaneC.RSC2.S04_Top (split by rsc2tree.py; term verbatim). -/

namespace CKLaneC.RSC2.S04_Top
open CKLaneC.RSCell

theorem t_041 : RegionPosI 13510798882111488 18014398509481984 13835058055282163712 18446744073709551616 9223372036854775808 13835058055282163712 :=
  (RegionPosI.split_s 11529215046068469760 (RegionPosI.split_b 15762598695796736 CKLaneC.RSC2.S04_0136.region CKLaneC.RSC2.S04_0137.region) (RegionPosI.split_b 15762598695796736 CKLaneC.RSC2.S04_0138.region CKLaneC.RSC2.S04_0139.region))

end CKLaneC.RSC2.S04_Top


