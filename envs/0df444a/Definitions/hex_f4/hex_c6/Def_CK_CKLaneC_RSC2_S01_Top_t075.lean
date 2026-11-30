-- Prove2me | Definitions.hex_f4.hex_c6.Def_CK_CKLaneC_RSC2_S01_Top_t075
-- name    : CK_CKLaneC_RSC2_S01_Top_t075
-- status  : Definition
-- author  : @tianyipeng
-- created : 2026-10-07T04:14:53.356026+00:00
-- url     : https://prove2.me/theorems/f4c67bbf-7528-4d24-9f64-f9817b07ce2c
-- title:
--   Courtade–Kumar proof module `CKLaneC.RSC2.S01_Top (subtrees t_075)` (transplant)
-- statement:
--   Verbatim transplant of the Lean module `CKLaneC.RSC2.S01_Top (subtrees t_075)` of the machine-checked proof of the general Courtade–Kumar theorem (the most informative Boolean function conjecture), so that the complete proof can be verified on this platform.
--
--   It is the original source with only two mechanical changes. Imports of project modules are redirected to their transplanted bundles `Definitions.Def_CK_*`. Declarations that already exist in earlier platform definition bundles of this mission are removed, and those bundles are imported instead, so every constant keeps a single platform identity.
--
--   The module contains both definitions and the lemmas proved alongside them in the source. They are kept together so the transplant stays faithful and every proof is re-checked by the server.
--
--   Source: Z. Chen, A. Gohari, A. Javanmard, H. Lin, V. Mirrokni, C. Nair, D. P. Woodruff, *A Proof of the Most Informative Boolean Function Conjecture*, arXiv:2609.24931 (2026). Lean development: https://github.com/dpwoodru/general-courtade-kumar-lean (Apache-2.0), module `CKLaneC.RSC2.S01_Top (subtrees t_075)` from release v1.0 (`sources_v3.tar.zst`).
-- source:
--   arXiv:2609.24931; https://github.com/dpwoodru/general-courtade-kumar-lean release v1.0, module CKLaneC.RSC2.S01_Top (subtrees t_075) (browse copy where available: https://github.com/dpwoodru/general-courtade-kumar-lean/blob/04b6fc3f75b10c3c43702a883ddf888b0608a9a0/browse/CKLaneC/RSC2/S01_Top (subtrees t_075).lean)

import Definitions.hex_b1.hex_a6.Def_CK_CKLaneC_RSCell_RegionI
import Definitions.hex_2e.hex_3a.Def_CK_CKLaneC_RSC2_S01_0224
import Definitions.hex_5a.hex_b5.Def_CK_CKLaneC_RSC2_S01_0225
import Definitions.hex_09.hex_33.Def_CK_CKLaneC_RSC2_S01_0226
import Definitions.hex_7a.hex_05.Def_CK_CKLaneC_RSC2_S01_0227
import Definitions.hex_23.hex_1d.Def_CK_CKLaneC_RSC2_S01_0228

/-! RA-stat cover: subtree of the root assembly of CKLaneC.RSC2.S01_Top (split by rsc2tree.py; term verbatim). -/

namespace CKLaneC.RSC2.S01_Top
open CKLaneC.RSCell

theorem t_075 : RegionPosI 1125899906842624 1407374883553280 4611686018427387904 9223372036854775808 9223372036854775808 13835058055282163712 :=
  (RegionPosI.split_s 11529215046068469760 (RegionPosI.split_b 1266637395197952 (RegionPosI.split_s 10376293541461622784 CKLaneC.RSC2.S01_0224.region CKLaneC.RSC2.S01_0225.region) CKLaneC.RSC2.S01_0226.region) (RegionPosI.split_b 1266637395197952 CKLaneC.RSC2.S01_0227.region CKLaneC.RSC2.S01_0228.region))

end CKLaneC.RSC2.S01_Top


