-- Prove2me | Definitions.hex_df.hex_fb.Def_CK_CKLaneC_RSC2_S06_Top_t001
-- name    : CK_CKLaneC_RSC2_S06_Top_t001
-- status  : Definition
-- author  : @tianyipeng
-- created : 2026-10-09T01:39:10.103795+00:00
-- url     : https://prove2.me/theorems/dffbb6a5-9196-4e26-8f50-c7a201b65cbe
-- title:
--   Courtade–Kumar proof module `CKLaneC.RSC2.S06_Top (subtrees t_001)` (transplant)
-- statement:
--   Verbatim transplant of the Lean module `CKLaneC.RSC2.S06_Top (subtrees t_001)` of the machine-checked proof of the general Courtade–Kumar theorem (the most informative Boolean function conjecture), so that the complete proof can be verified on this platform.
--
--   It is the original source with only two mechanical changes. Imports of project modules are redirected to their transplanted bundles `Definitions.Def_CK_*`. Declarations that already exist in earlier platform definition bundles of this mission are removed, and those bundles are imported instead, so every constant keeps a single platform identity.
--
--   The module contains both definitions and the lemmas proved alongside them in the source. They are kept together so the transplant stays faithful and every proof is re-checked by the server.
--
--   Source: Z. Chen, A. Gohari, A. Javanmard, H. Lin, V. Mirrokni, C. Nair, D. P. Woodruff, *A Proof of the Most Informative Boolean Function Conjecture*, arXiv:2609.24931 (2026). Lean development: https://github.com/dpwoodru/general-courtade-kumar-lean (Apache-2.0), module `CKLaneC.RSC2.S06_Top (subtrees t_001)` from release v1.0 (`sources_v3.tar.zst`).
-- source:
--   arXiv:2609.24931; https://github.com/dpwoodru/general-courtade-kumar-lean release v1.0, module CKLaneC.RSC2.S06_Top (subtrees t_001) (browse copy where available: https://github.com/dpwoodru/general-courtade-kumar-lean/blob/04b6fc3f75b10c3c43702a883ddf888b0608a9a0/browse/CKLaneC/RSC2/S06_Top (subtrees t_001).lean)

import Definitions.hex_b1.hex_a6.Def_CK_CKLaneC_RSCell_RegionI
import Definitions.hex_4a.hex_f5.Def_CK_CKLaneC_RSC2_S06_0004
import Definitions.hex_33.hex_f1.Def_CK_CKLaneC_RSC2_S06_0005
import Definitions.hex_42.hex_60.Def_CK_CKLaneC_RSC2_S06_0006
import Definitions.hex_3a.hex_58.Def_CK_CKLaneC_RSC2_S06_0007
import Definitions.hex_02.hex_f5.Def_CK_CKLaneC_RSC2_S06_0008

/-! RA-stat cover: subtree of the root assembly of CKLaneC.RSC2.S06_Top (split by rsc2tree.py; term verbatim). -/

namespace CKLaneC.RSC2.S06_Top
open CKLaneC.RSCell

theorem t_001 : RegionPosI 36028797018963968 72057594037927936 4611686018427387904 9223372036854775808 2305843009213693952 3458764513820540928 :=
  (RegionPosI.split_b 54043195528445952 (RegionPosI.split_b 45035996273704960 (RegionPosI.split_s 2882303761517117440 CKLaneC.RSC2.S06_0004.region CKLaneC.RSC2.S06_0005.region) CKLaneC.RSC2.S06_0006.region) (RegionPosI.split_s 2882303761517117440 CKLaneC.RSC2.S06_0007.region CKLaneC.RSC2.S06_0008.region))

end CKLaneC.RSC2.S06_Top


