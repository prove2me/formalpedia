-- Prove2me | Definitions.hex_44.hex_11.Def_CK_CKLaneC_RSC2_S10_Top_q00_t000
-- name    : CK_CKLaneC_RSC2_S10_Top_q00_t000
-- status  : Definition
-- author  : @tianyipeng
-- created : 2026-10-07T19:00:16.352051+00:00
-- url     : https://prove2.me/theorems/4411e22b-857c-469c-8a75-bca33aa6c01a
-- title:
--   Courtade–Kumar proof module `CKLaneC.RSC2.S10_Top (subtrees t_000)` (transplant)
-- statement:
--   Verbatim transplant of the Lean module `CKLaneC.RSC2.S10_Top (subtrees t_000)` of the machine-checked proof of the general Courtade–Kumar theorem (the most informative Boolean function conjecture), so that the complete proof can be verified on this platform.
--
--   It is the original source with only two mechanical changes. Imports of project modules are redirected to their transplanted bundles `Definitions.Def_CK_*`. Declarations that already exist in earlier platform definition bundles of this mission are removed, and those bundles are imported instead, so every constant keeps a single platform identity.
--
--   The module contains both definitions and the lemmas proved alongside them in the source. They are kept together so the transplant stays faithful and every proof is re-checked by the server.
--
--   Source: Z. Chen, A. Gohari, A. Javanmard, H. Lin, V. Mirrokni, C. Nair, D. P. Woodruff, *A Proof of the Most Informative Boolean Function Conjecture*, arXiv:2609.24931 (2026). Lean development: https://github.com/dpwoodru/general-courtade-kumar-lean (Apache-2.0), module `CKLaneC.RSC2.S10_Top (subtrees t_000)` from release v1.0 (`sources_v3.tar.zst`).
-- source:
--   arXiv:2609.24931; https://github.com/dpwoodru/general-courtade-kumar-lean release v1.0, module CKLaneC.RSC2.S10_Top (subtrees t_000) (browse copy where available: https://github.com/dpwoodru/general-courtade-kumar-lean/blob/04b6fc3f75b10c3c43702a883ddf888b0608a9a0/browse/CKLaneC/RSC2/S10_Top (subtrees t_000).lean)

import Definitions.hex_b1.hex_a6.Def_CK_CKLaneC_RSCell_RegionI
import Definitions.hex_f9.hex_97.Def_CK_CKLaneC_RSC2_S10_0000
import Definitions.hex_f4.hex_d7.Def_CK_CKLaneC_RSC2_S10_0001
import Definitions.hex_da.hex_d2.Def_CK_CKLaneC_RSC2_S10_0002

/-! RA-stat cover: subtree of the root assembly of CKLaneC.RSC2.S10_Top (split by rsc2tree.py; term verbatim). -/

namespace CKLaneC.RSC2.S10_Top
open CKLaneC.RSCell

theorem t_000 : RegionPosI 576460752303423488 1152921504606846976 0 4611686018427387904 2305843009213693952 3458764513820540928 :=
  (RegionPosI.split_b 864691128455135232 (RegionPosI.split_b 720575940379279360 CKLaneC.RSC2.S10_0000.region CKLaneC.RSC2.S10_0001.region) CKLaneC.RSC2.S10_0002.region)

end CKLaneC.RSC2.S10_Top


