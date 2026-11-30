-- Prove2me | Definitions.hex_78.hex_0e.Def_CK_CKLaneC_RSC2_S02_Top_q00_t075
-- name    : CK_CKLaneC_RSC2_S02_Top_q00_t075
-- status  : Definition
-- author  : @tianyipeng
-- created : 2026-10-06T03:12:39.777978+00:00
-- url     : https://prove2.me/theorems/780e46f5-bfa3-438d-b73f-6f69bf6d5093
-- title:
--   Courtade–Kumar proof module `CKLaneC.RSC2.S02_Top (subtrees t_075)` (transplant)
-- statement:
--   Verbatim transplant of the Lean module `CKLaneC.RSC2.S02_Top (subtrees t_075)` of the machine-checked proof of the general Courtade–Kumar theorem (the most informative Boolean function conjecture), so that the complete proof can be verified on this platform.
--
--   It is the original source with only two mechanical changes. Imports of project modules are redirected to their transplanted bundles `Definitions.Def_CK_*`. Declarations that already exist in earlier platform definition bundles of this mission are removed, and those bundles are imported instead, so every constant keeps a single platform identity.
--
--   The module contains both definitions and the lemmas proved alongside them in the source. They are kept together so the transplant stays faithful and every proof is re-checked by the server.
--
--   Source: Z. Chen, A. Gohari, A. Javanmard, H. Lin, V. Mirrokni, C. Nair, D. P. Woodruff, *A Proof of the Most Informative Boolean Function Conjecture*, arXiv:2609.24931 (2026). Lean development: https://github.com/dpwoodru/general-courtade-kumar-lean (Apache-2.0), module `CKLaneC.RSC2.S02_Top (subtrees t_075)` from release v1.0 (`sources_v3.tar.zst`).
-- source:
--   arXiv:2609.24931; https://github.com/dpwoodru/general-courtade-kumar-lean release v1.0, module CKLaneC.RSC2.S02_Top (subtrees t_075) (browse copy where available: https://github.com/dpwoodru/general-courtade-kumar-lean/blob/04b6fc3f75b10c3c43702a883ddf888b0608a9a0/browse/CKLaneC/RSC2/S02_Top (subtrees t_075).lean)

import Definitions.hex_b1.hex_a6.Def_CK_CKLaneC_RSCell_RegionI
import Definitions.hex_07.hex_43.Def_CK_CKLaneC_RSC2_S02_0231
import Definitions.hex_12.hex_80.Def_CK_CKLaneC_RSC2_S02_0232
import Definitions.hex_ae.hex_64.Def_CK_CKLaneC_RSC2_S02_0233
import Definitions.hex_2a.hex_d6.Def_CK_CKLaneC_RSC2_S02_0234

/-! RA-stat cover: subtree of the root assembly of CKLaneC.RSC2.S02_Top (split by rsc2tree.py; term verbatim). -/

namespace CKLaneC.RSC2.S02_Top
open CKLaneC.RSCell

theorem t_075 : RegionPosI 3377699720527872 4503599627370496 4611686018427387904 9223372036854775808 13835058055282163712 18446744073709551616 :=
  (RegionPosI.split_b 3940649673949184 (RegionPosI.split_s 16140901064495857664 CKLaneC.RSC2.S02_0231.region CKLaneC.RSC2.S02_0232.region) (RegionPosI.split_s 16140901064495857664 CKLaneC.RSC2.S02_0233.region CKLaneC.RSC2.S02_0234.region))

end CKLaneC.RSC2.S02_Top


