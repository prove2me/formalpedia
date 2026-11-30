-- Prove2me | Definitions.hex_65.hex_42.Def_CK_CKLaneC_RSC2_S06_Top_t012
-- name    : CK_CKLaneC_RSC2_S06_Top_t012
-- status  : Definition
-- author  : @tianyipeng
-- created : 2026-10-08T12:54:58.915575+00:00
-- url     : https://prove2.me/theorems/65429c2f-0e5e-4ec1-91b5-e3ba5c0e5830
-- title:
--   Courtade–Kumar proof module `CKLaneC.RSC2.S06_Top (subtrees t_012)` (transplant)
-- statement:
--   Verbatim transplant of the Lean module `CKLaneC.RSC2.S06_Top (subtrees t_012)` of the machine-checked proof of the general Courtade–Kumar theorem (the most informative Boolean function conjecture), so that the complete proof can be verified on this platform.
--
--   It is the original source with only two mechanical changes. Imports of project modules are redirected to their transplanted bundles `Definitions.Def_CK_*`. Declarations that already exist in earlier platform definition bundles of this mission are removed, and those bundles are imported instead, so every constant keeps a single platform identity.
--
--   The module contains both definitions and the lemmas proved alongside them in the source. They are kept together so the transplant stays faithful and every proof is re-checked by the server.
--
--   Source: Z. Chen, A. Gohari, A. Javanmard, H. Lin, V. Mirrokni, C. Nair, D. P. Woodruff, *A Proof of the Most Informative Boolean Function Conjecture*, arXiv:2609.24931 (2026). Lean development: https://github.com/dpwoodru/general-courtade-kumar-lean (Apache-2.0), module `CKLaneC.RSC2.S06_Top (subtrees t_012)` from release v1.0 (`sources_v3.tar.zst`).
-- source:
--   arXiv:2609.24931; https://github.com/dpwoodru/general-courtade-kumar-lean release v1.0, module CKLaneC.RSC2.S06_Top (subtrees t_012) (browse copy where available: https://github.com/dpwoodru/general-courtade-kumar-lean/blob/04b6fc3f75b10c3c43702a883ddf888b0608a9a0/browse/CKLaneC/RSC2/S06_Top (subtrees t_012).lean)

import Definitions.hex_b1.hex_a6.Def_CK_CKLaneC_RSCell_RegionI
import Definitions.hex_01.hex_1e.Def_CK_CKLaneC_RSC2_S06_0035
import Definitions.hex_ff.hex_5f.Def_CK_CKLaneC_RSC2_S06_0036
import Definitions.hex_dc.hex_58.Def_CK_CKLaneC_RSC2_S06_0037
import Definitions.hex_47.hex_b5.Def_CK_CKLaneC_RSC2_S06_0038
import Definitions.hex_7d.hex_9d.Def_CK_CKLaneC_RSC2_S06_0039

/-! RA-stat cover: subtree of the root assembly of CKLaneC.RSC2.S06_Top (split by rsc2tree.py; term verbatim). -/

namespace CKLaneC.RSC2.S06_Top
open CKLaneC.RSCell

theorem t_012 : RegionPosI 36028797018963968 72057594037927936 0 4611686018427387904 4611686018427387904 6917529027641081856 :=
  (RegionPosI.split_b 54043195528445952 (RegionPosI.split_b 45035996273704960 (RegionPosI.split_s 5764607523034234880 CKLaneC.RSC2.S06_0035.region CKLaneC.RSC2.S06_0036.region) CKLaneC.RSC2.S06_0037.region) (RegionPosI.split_s 5764607523034234880 CKLaneC.RSC2.S06_0038.region CKLaneC.RSC2.S06_0039.region))

end CKLaneC.RSC2.S06_Top


