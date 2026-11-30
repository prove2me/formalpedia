-- Prove2me | Definitions.hex_0b.hex_12.Def_CK_CKLaneC_RSC2_S00_Top_t040
-- name    : CK_CKLaneC_RSC2_S00_Top_t040
-- status  : Definition
-- author  : @tianyipeng
-- created : 2026-10-10T14:51:45.455875+00:00
-- url     : https://prove2.me/theorems/0b1295d4-7ec5-4c87-8f1a-38793b18b752
-- title:
--   Courtade–Kumar proof module `CKLaneC.RSC2.S00_Top (subtrees t_040)` (transplant)
-- statement:
--   Verbatim transplant of the Lean module `CKLaneC.RSC2.S00_Top (subtrees t_040)` of the machine-checked proof of the general Courtade–Kumar theorem (the most informative Boolean function conjecture), so that the complete proof can be verified on this platform.
--
--   It is the original source with only two mechanical changes. Imports of project modules are redirected to their transplanted bundles `Definitions.Def_CK_*`. Declarations that already exist in earlier platform definition bundles of this mission are removed, and those bundles are imported instead, so every constant keeps a single platform identity.
--
--   The module contains both definitions and the lemmas proved alongside them in the source. They are kept together so the transplant stays faithful and every proof is re-checked by the server.
--
--   Source: Z. Chen, A. Gohari, A. Javanmard, H. Lin, V. Mirrokni, C. Nair, D. P. Woodruff, *A Proof of the Most Informative Boolean Function Conjecture*, arXiv:2609.24931 (2026). Lean development: https://github.com/dpwoodru/general-courtade-kumar-lean (Apache-2.0), module `CKLaneC.RSC2.S00_Top (subtrees t_040)` from release v1.0 (`sources_v3.tar.zst`).
-- source:
--   arXiv:2609.24931; https://github.com/dpwoodru/general-courtade-kumar-lean release v1.0, module CKLaneC.RSC2.S00_Top (subtrees t_040) (browse copy where available: https://github.com/dpwoodru/general-courtade-kumar-lean/blob/04b6fc3f75b10c3c43702a883ddf888b0608a9a0/browse/CKLaneC/RSC2/S00_Top (subtrees t_040).lean)

import Definitions.hex_b1.hex_a6.Def_CK_CKLaneC_RSCell_RegionI
import Definitions.hex_3a.hex_b3.Def_CK_CKLaneC_RSC2_S00_Top_t034
import Definitions.hex_36.hex_5d.Def_CK_CKLaneC_RSC2_S00_Top_t039

/-! RA-stat cover: subtree of the root assembly of CKLaneC.RSC2.S00_Top (split by rsc2tree.py; term verbatim). -/

namespace CKLaneC.RSC2.S00_Top
open CKLaneC.RSCell

theorem t_040 : RegionPosI 844424930131968 1125899906842624 0 18446744073709551616 9223372036854775808 13835058055282163712 :=
  (RegionPosI.split_t 9223372036854775808 CKLaneC.RSC2.S00_Top.t_034 CKLaneC.RSC2.S00_Top.t_039)

end CKLaneC.RSC2.S00_Top


