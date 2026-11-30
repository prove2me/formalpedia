-- Prove2me | Definitions.hex_7d.hex_c5.Def_CK_CKLaneC_RSC2_S01_Top_t078
-- name    : CK_CKLaneC_RSC2_S01_Top_t078
-- status  : Definition
-- author  : @tianyipeng
-- created : 2026-10-07T13:27:29.50137+00:00
-- url     : https://prove2.me/theorems/7dc5bcac-bc36-4ec6-9288-341239968dfd
-- title:
--   Courtade–Kumar proof module `CKLaneC.RSC2.S01_Top (subtrees t_078)` (transplant)
-- statement:
--   Verbatim transplant of the Lean module `CKLaneC.RSC2.S01_Top (subtrees t_078)` of the machine-checked proof of the general Courtade–Kumar theorem (the most informative Boolean function conjecture), so that the complete proof can be verified on this platform.
--
--   It is the original source with only two mechanical changes. Imports of project modules are redirected to their transplanted bundles `Definitions.Def_CK_*`. Declarations that already exist in earlier platform definition bundles of this mission are removed, and those bundles are imported instead, so every constant keeps a single platform identity.
--
--   The module contains both definitions and the lemmas proved alongside them in the source. They are kept together so the transplant stays faithful and every proof is re-checked by the server.
--
--   Source: Z. Chen, A. Gohari, A. Javanmard, H. Lin, V. Mirrokni, C. Nair, D. P. Woodruff, *A Proof of the Most Informative Boolean Function Conjecture*, arXiv:2609.24931 (2026). Lean development: https://github.com/dpwoodru/general-courtade-kumar-lean (Apache-2.0), module `CKLaneC.RSC2.S01_Top (subtrees t_078)` from release v1.0 (`sources_v3.tar.zst`).
-- source:
--   arXiv:2609.24931; https://github.com/dpwoodru/general-courtade-kumar-lean release v1.0, module CKLaneC.RSC2.S01_Top (subtrees t_078) (browse copy where available: https://github.com/dpwoodru/general-courtade-kumar-lean/blob/04b6fc3f75b10c3c43702a883ddf888b0608a9a0/browse/CKLaneC/RSC2/S01_Top (subtrees t_078).lean)

import Definitions.hex_b1.hex_a6.Def_CK_CKLaneC_RSCell_RegionI
import Definitions.hex_3f.hex_21.Def_CK_CKLaneC_RSC2_S01_0233
import Definitions.hex_1e.hex_8d.Def_CK_CKLaneC_RSC2_S01_0234
import Definitions.hex_78.hex_5a.Def_CK_CKLaneC_RSC2_S01_0235
import Definitions.hex_f7.hex_df.Def_CK_CKLaneC_RSC2_S01_0236
import Definitions.hex_95.hex_05.Def_CK_CKLaneC_RSC2_S01_0237
import Definitions.hex_a4.hex_1b.Def_CK_CKLaneC_RSC2_S01_0238

/-! RA-stat cover: subtree of the root assembly of CKLaneC.RSC2.S01_Top (split by rsc2tree.py; term verbatim). -/

namespace CKLaneC.RSC2.S01_Top
open CKLaneC.RSCell

theorem t_078 : RegionPosI 1688849860263936 2251799813685248 4611686018427387904 9223372036854775808 9223372036854775808 13835058055282163712 :=
  (RegionPosI.split_s 11529215046068469760 (RegionPosI.split_b 1970324836974592 (RegionPosI.split_s 10376293541461622784 CKLaneC.RSC2.S01_0233.region CKLaneC.RSC2.S01_0234.region) CKLaneC.RSC2.S01_0235.region) (RegionPosI.split_b 1970324836974592 (RegionPosI.split_s 12682136550675316736 CKLaneC.RSC2.S01_0236.region CKLaneC.RSC2.S01_0237.region) CKLaneC.RSC2.S01_0238.region))

end CKLaneC.RSC2.S01_Top


