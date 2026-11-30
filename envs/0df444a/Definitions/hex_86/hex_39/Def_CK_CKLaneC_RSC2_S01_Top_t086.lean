-- Prove2me | Definitions.hex_86.hex_39.Def_CK_CKLaneC_RSC2_S01_Top_t086
-- name    : CK_CKLaneC_RSC2_S01_Top_t086
-- status  : Definition
-- author  : @tianyipeng
-- created : 2026-10-06T15:29:45.265037+00:00
-- url     : https://prove2.me/theorems/863987bc-8b6d-4fe4-97ff-3b7b3bdd9d05
-- title:
--   Courtade–Kumar proof module `CKLaneC.RSC2.S01_Top (subtrees t_086)` (transplant)
-- statement:
--   Verbatim transplant of the Lean module `CKLaneC.RSC2.S01_Top (subtrees t_086)` of the machine-checked proof of the general Courtade–Kumar theorem (the most informative Boolean function conjecture), so that the complete proof can be verified on this platform.
--
--   It is the original source with only two mechanical changes. Imports of project modules are redirected to their transplanted bundles `Definitions.Def_CK_*`. Declarations that already exist in earlier platform definition bundles of this mission are removed, and those bundles are imported instead, so every constant keeps a single platform identity.
--
--   The module contains both definitions and the lemmas proved alongside them in the source. They are kept together so the transplant stays faithful and every proof is re-checked by the server.
--
--   Source: Z. Chen, A. Gohari, A. Javanmard, H. Lin, V. Mirrokni, C. Nair, D. P. Woodruff, *A Proof of the Most Informative Boolean Function Conjecture*, arXiv:2609.24931 (2026). Lean development: https://github.com/dpwoodru/general-courtade-kumar-lean (Apache-2.0), module `CKLaneC.RSC2.S01_Top (subtrees t_086)` from release v1.0 (`sources_v3.tar.zst`).
-- source:
--   arXiv:2609.24931; https://github.com/dpwoodru/general-courtade-kumar-lean release v1.0, module CKLaneC.RSC2.S01_Top (subtrees t_086) (browse copy where available: https://github.com/dpwoodru/general-courtade-kumar-lean/blob/04b6fc3f75b10c3c43702a883ddf888b0608a9a0/browse/CKLaneC/RSC2/S01_Top (subtrees t_086).lean)

import Definitions.hex_b1.hex_a6.Def_CK_CKLaneC_RSCell_RegionI
import Definitions.hex_f3.hex_7d.Def_CK_CKLaneC_RSC2_S01_0255
import Definitions.hex_c3.hex_c0.Def_CK_CKLaneC_RSC2_S01_0256
import Definitions.hex_4e.hex_67.Def_CK_CKLaneC_RSC2_S01_0257
import Definitions.hex_ec.hex_d3.Def_CK_CKLaneC_RSC2_S01_0258
import Definitions.hex_38.hex_3b.Def_CK_CKLaneC_RSC2_S01_0259
import Definitions.hex_c4.hex_06.Def_CK_CKLaneC_RSC2_S01_0260
import Definitions.hex_d9.hex_39.Def_CK_CKLaneC_RSC2_S01_0261

/-! RA-stat cover: subtree of the root assembly of CKLaneC.RSC2.S01_Top (split by rsc2tree.py; term verbatim). -/

namespace CKLaneC.RSC2.S01_Top
open CKLaneC.RSCell

theorem t_086 : RegionPosI 1125899906842624 1407374883553280 13835058055282163712 18446744073709551616 9223372036854775808 11529215046068469760 :=
  (RegionPosI.split_b 1266637395197952 (RegionPosI.split_s 10376293541461622784 (RegionPosI.split_b 1196268651020288 CKLaneC.RSC2.S01_0255.region CKLaneC.RSC2.S01_0256.region) (RegionPosI.split_b 1196268651020288 CKLaneC.RSC2.S01_0257.region CKLaneC.RSC2.S01_0258.region)) (RegionPosI.split_s 10376293541461622784 (RegionPosI.split_s 9799832789158199296 CKLaneC.RSC2.S01_0259.region CKLaneC.RSC2.S01_0260.region) CKLaneC.RSC2.S01_0261.region))

end CKLaneC.RSC2.S01_Top


