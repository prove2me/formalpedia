-- Prove2me | Definitions.hex_2b.hex_42.Def_CK_CKLaneC_RSC2_S01_Top_t087
-- name    : CK_CKLaneC_RSC2_S01_Top_t087
-- status  : Definition
-- author  : @tianyipeng
-- created : 2026-10-06T02:54:08.179975+00:00
-- url     : https://prove2.me/theorems/2b42e255-0a65-4457-b9d5-0d4bc354c8c9
-- title:
--   Courtade–Kumar proof module `CKLaneC.RSC2.S01_Top (subtrees t_087)` (transplant)
-- statement:
--   Verbatim transplant of the Lean module `CKLaneC.RSC2.S01_Top (subtrees t_087)` of the machine-checked proof of the general Courtade–Kumar theorem (the most informative Boolean function conjecture), so that the complete proof can be verified on this platform.
--
--   It is the original source with only two mechanical changes. Imports of project modules are redirected to their transplanted bundles `Definitions.Def_CK_*`. Declarations that already exist in earlier platform definition bundles of this mission are removed, and those bundles are imported instead, so every constant keeps a single platform identity.
--
--   The module contains both definitions and the lemmas proved alongside them in the source. They are kept together so the transplant stays faithful and every proof is re-checked by the server.
--
--   Source: Z. Chen, A. Gohari, A. Javanmard, H. Lin, V. Mirrokni, C. Nair, D. P. Woodruff, *A Proof of the Most Informative Boolean Function Conjecture*, arXiv:2609.24931 (2026). Lean development: https://github.com/dpwoodru/general-courtade-kumar-lean (Apache-2.0), module `CKLaneC.RSC2.S01_Top (subtrees t_087)` from release v1.0 (`sources_v3.tar.zst`).
-- source:
--   arXiv:2609.24931; https://github.com/dpwoodru/general-courtade-kumar-lean release v1.0, module CKLaneC.RSC2.S01_Top (subtrees t_087) (browse copy where available: https://github.com/dpwoodru/general-courtade-kumar-lean/blob/04b6fc3f75b10c3c43702a883ddf888b0608a9a0/browse/CKLaneC/RSC2/S01_Top (subtrees t_087).lean)

import Definitions.hex_b1.hex_a6.Def_CK_CKLaneC_RSCell_RegionI
import Definitions.hex_aa.hex_a5.Def_CK_CKLaneC_RSC2_S01_0262
import Definitions.hex_a1.hex_7c.Def_CK_CKLaneC_RSC2_S01_0263
import Definitions.hex_67.hex_6a.Def_CK_CKLaneC_RSC2_S01_0264

/-! RA-stat cover: subtree of the root assembly of CKLaneC.RSC2.S01_Top (split by rsc2tree.py; term verbatim). -/

namespace CKLaneC.RSC2.S01_Top
open CKLaneC.RSCell

theorem t_087 : RegionPosI 1125899906842624 1407374883553280 13835058055282163712 18446744073709551616 11529215046068469760 13835058055282163712 :=
  (RegionPosI.split_b 1266637395197952 (RegionPosI.split_s 12682136550675316736 CKLaneC.RSC2.S01_0262.region CKLaneC.RSC2.S01_0263.region) CKLaneC.RSC2.S01_0264.region)

end CKLaneC.RSC2.S01_Top


