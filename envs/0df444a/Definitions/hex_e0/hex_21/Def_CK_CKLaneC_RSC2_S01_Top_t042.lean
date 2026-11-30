-- Prove2me | Definitions.hex_e0.hex_21.Def_CK_CKLaneC_RSC2_S01_Top_t042
-- name    : CK_CKLaneC_RSC2_S01_Top_t042
-- status  : Definition
-- author  : @tianyipeng
-- created : 2026-10-07T03:26:42.010413+00:00
-- url     : https://prove2.me/theorems/e021ea76-4f68-462c-b8c6-aac33ffb53b4
-- title:
--   Courtade–Kumar proof module `CKLaneC.RSC2.S01_Top (subtrees t_042)` (transplant)
-- statement:
--   Verbatim transplant of the Lean module `CKLaneC.RSC2.S01_Top (subtrees t_042)` of the machine-checked proof of the general Courtade–Kumar theorem (the most informative Boolean function conjecture), so that the complete proof can be verified on this platform.
--
--   It is the original source with only two mechanical changes. Imports of project modules are redirected to their transplanted bundles `Definitions.Def_CK_*`. Declarations that already exist in earlier platform definition bundles of this mission are removed, and those bundles are imported instead, so every constant keeps a single platform identity.
--
--   The module contains both definitions and the lemmas proved alongside them in the source. They are kept together so the transplant stays faithful and every proof is re-checked by the server.
--
--   Source: Z. Chen, A. Gohari, A. Javanmard, H. Lin, V. Mirrokni, C. Nair, D. P. Woodruff, *A Proof of the Most Informative Boolean Function Conjecture*, arXiv:2609.24931 (2026). Lean development: https://github.com/dpwoodru/general-courtade-kumar-lean (Apache-2.0), module `CKLaneC.RSC2.S01_Top (subtrees t_042)` from release v1.0 (`sources_v3.tar.zst`).
-- source:
--   arXiv:2609.24931; https://github.com/dpwoodru/general-courtade-kumar-lean release v1.0, module CKLaneC.RSC2.S01_Top (subtrees t_042) (browse copy where available: https://github.com/dpwoodru/general-courtade-kumar-lean/blob/04b6fc3f75b10c3c43702a883ddf888b0608a9a0/browse/CKLaneC/RSC2/S01_Top (subtrees t_042).lean)

import Definitions.hex_b1.hex_a6.Def_CK_CKLaneC_RSCell_RegionI
import Definitions.hex_1a.hex_42.Def_CK_CKLaneC_RSC2_S01_0133
import Definitions.hex_b5.hex_14.Def_CK_CKLaneC_RSC2_S01_0134
import Definitions.hex_2f.hex_2d.Def_CK_CKLaneC_RSC2_S01_0135
import Definitions.hex_35.hex_cf.Def_CK_CKLaneC_RSC2_S01_0136

/-! RA-stat cover: subtree of the root assembly of CKLaneC.RSC2.S01_Top (split by rsc2tree.py; term verbatim). -/

namespace CKLaneC.RSC2.S01_Top
open CKLaneC.RSCell

theorem t_042 : RegionPosI 1407374883553280 1688849860263936 9223372036854775808 13835058055282163712 4611686018427387904 6917529027641081856 :=
  (RegionPosI.split_s 5764607523034234880 (RegionPosI.split_s 5188146770730811392 CKLaneC.RSC2.S01_0133.region CKLaneC.RSC2.S01_0134.region) (RegionPosI.split_b 1548112371908608 CKLaneC.RSC2.S01_0135.region CKLaneC.RSC2.S01_0136.region))

end CKLaneC.RSC2.S01_Top


