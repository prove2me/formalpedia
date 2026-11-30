-- Prove2me | Definitions.hex_57.hex_5c.Def_CK_CKLaneC_RSC2_S04_Top_q00_t037
-- name    : CK_CKLaneC_RSC2_S04_Top_q00_t037
-- status  : Definition
-- author  : @tianyipeng
-- created : 2026-10-06T03:06:24.846364+00:00
-- url     : https://prove2.me/theorems/575c67e2-1563-4d01-acbe-a40305b6de35
-- title:
--   Courtade–Kumar proof module `CKLaneC.RSC2.S04_Top (subtrees t_037)` (transplant)
-- statement:
--   Verbatim transplant of the Lean module `CKLaneC.RSC2.S04_Top (subtrees t_037)` of the machine-checked proof of the general Courtade–Kumar theorem (the most informative Boolean function conjecture), so that the complete proof can be verified on this platform.
--
--   It is the original source with only two mechanical changes. Imports of project modules are redirected to their transplanted bundles `Definitions.Def_CK_*`. Declarations that already exist in earlier platform definition bundles of this mission are removed, and those bundles are imported instead, so every constant keeps a single platform identity.
--
--   The module contains both definitions and the lemmas proved alongside them in the source. They are kept together so the transplant stays faithful and every proof is re-checked by the server.
--
--   Source: Z. Chen, A. Gohari, A. Javanmard, H. Lin, V. Mirrokni, C. Nair, D. P. Woodruff, *A Proof of the Most Informative Boolean Function Conjecture*, arXiv:2609.24931 (2026). Lean development: https://github.com/dpwoodru/general-courtade-kumar-lean (Apache-2.0), module `CKLaneC.RSC2.S04_Top (subtrees t_037)` from release v1.0 (`sources_v3.tar.zst`).
-- source:
--   arXiv:2609.24931; https://github.com/dpwoodru/general-courtade-kumar-lean release v1.0, module CKLaneC.RSC2.S04_Top (subtrees t_037) (browse copy where available: https://github.com/dpwoodru/general-courtade-kumar-lean/blob/04b6fc3f75b10c3c43702a883ddf888b0608a9a0/browse/CKLaneC/RSC2/S04_Top (subtrees t_037).lean)

import Definitions.hex_b1.hex_a6.Def_CK_CKLaneC_RSCell_RegionI
import Definitions.hex_40.hex_06.Def_CK_CKLaneC_RSC2_S04_0121
import Definitions.hex_c7.hex_a9.Def_CK_CKLaneC_RSC2_S04_0122
import Definitions.hex_05.hex_51.Def_CK_CKLaneC_RSC2_S04_0123
import Definitions.hex_01.hex_f0.Def_CK_CKLaneC_RSC2_S04_0124
import Definitions.hex_e1.hex_7e.Def_CK_CKLaneC_RSC2_S04_0125

/-! RA-stat cover: subtree of the root assembly of CKLaneC.RSC2.S04_Top (split by rsc2tree.py; term verbatim). -/

namespace CKLaneC.RSC2.S04_Top
open CKLaneC.RSCell

theorem t_037 : RegionPosI 9007199254740992 13510798882111488 9223372036854775808 13835058055282163712 9223372036854775808 13835058055282163712 :=
  (RegionPosI.split_b 11258999068426240 (RegionPosI.split_s 11529215046068469760 (RegionPosI.split_b 10133099161583616 CKLaneC.RSC2.S04_0121.region CKLaneC.RSC2.S04_0122.region) CKLaneC.RSC2.S04_0123.region) (RegionPosI.split_s 11529215046068469760 CKLaneC.RSC2.S04_0124.region CKLaneC.RSC2.S04_0125.region))

end CKLaneC.RSC2.S04_Top


