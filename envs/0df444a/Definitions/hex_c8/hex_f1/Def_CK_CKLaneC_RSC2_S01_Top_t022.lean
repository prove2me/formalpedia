-- Prove2me | Definitions.hex_c8.hex_f1.Def_CK_CKLaneC_RSC2_S01_Top_t022
-- name    : CK_CKLaneC_RSC2_S01_Top_t022
-- status  : Definition
-- author  : @tianyipeng
-- created : 2026-10-07T05:09:41.324676+00:00
-- url     : https://prove2.me/theorems/c8f1f017-3a8e-44f7-9580-51646d204c3f
-- title:
--   Courtade–Kumar proof module `CKLaneC.RSC2.S01_Top (subtrees t_022)` (transplant)
-- statement:
--   Verbatim transplant of the Lean module `CKLaneC.RSC2.S01_Top (subtrees t_022)` of the machine-checked proof of the general Courtade–Kumar theorem (the most informative Boolean function conjecture), so that the complete proof can be verified on this platform.
--
--   It is the original source with only two mechanical changes. Imports of project modules are redirected to their transplanted bundles `Definitions.Def_CK_*`. Declarations that already exist in earlier platform definition bundles of this mission are removed, and those bundles are imported instead, so every constant keeps a single platform identity.
--
--   The module contains both definitions and the lemmas proved alongside them in the source. They are kept together so the transplant stays faithful and every proof is re-checked by the server.
--
--   Source: Z. Chen, A. Gohari, A. Javanmard, H. Lin, V. Mirrokni, C. Nair, D. P. Woodruff, *A Proof of the Most Informative Boolean Function Conjecture*, arXiv:2609.24931 (2026). Lean development: https://github.com/dpwoodru/general-courtade-kumar-lean (Apache-2.0), module `CKLaneC.RSC2.S01_Top (subtrees t_022)` from release v1.0 (`sources_v3.tar.zst`).
-- source:
--   arXiv:2609.24931; https://github.com/dpwoodru/general-courtade-kumar-lean release v1.0, module CKLaneC.RSC2.S01_Top (subtrees t_022) (browse copy where available: https://github.com/dpwoodru/general-courtade-kumar-lean/blob/04b6fc3f75b10c3c43702a883ddf888b0608a9a0/browse/CKLaneC/RSC2/S01_Top (subtrees t_022).lean)

import Definitions.hex_b1.hex_a6.Def_CK_CKLaneC_RSCell_RegionI
import Definitions.hex_ae.hex_fe.Def_CK_CKLaneC_RSC2_S01_0068
import Definitions.hex_f0.hex_6d.Def_CK_CKLaneC_RSC2_S01_0069
import Definitions.hex_31.hex_01.Def_CK_CKLaneC_RSC2_S01_0070
import Definitions.hex_88.hex_9c.Def_CK_CKLaneC_RSC2_S01_0071
import Definitions.hex_a9.hex_f6.Def_CK_CKLaneC_RSC2_S01_0072
import Definitions.hex_40.hex_41.Def_CK_CKLaneC_RSC2_S01_0073

/-! RA-stat cover: subtree of the root assembly of CKLaneC.RSC2.S01_Top (split by rsc2tree.py; term verbatim). -/

namespace CKLaneC.RSC2.S01_Top
open CKLaneC.RSCell

theorem t_022 : RegionPosI 1125899906842624 1688849860263936 4611686018427387904 9223372036854775808 3458764513820540928 4611686018427387904 :=
  (RegionPosI.split_b 1407374883553280 (RegionPosI.split_s 4035225266123964416 (RegionPosI.split_b 1266637395197952 CKLaneC.RSC2.S01_0068.region CKLaneC.RSC2.S01_0069.region) (RegionPosI.split_b 1266637395197952 CKLaneC.RSC2.S01_0070.region CKLaneC.RSC2.S01_0071.region)) (RegionPosI.split_s 4035225266123964416 CKLaneC.RSC2.S01_0072.region CKLaneC.RSC2.S01_0073.region))

end CKLaneC.RSC2.S01_Top


