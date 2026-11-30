-- Prove2me | Definitions.hex_f1.hex_0a.Def_CK_CKLaneC_RSC2_S02_Top_q00_t021_t004
-- name    : CK_CKLaneC_RSC2_S02_Top_q00_t021_t004
-- status  : Definition
-- author  : @tianyipeng
-- created : 2026-10-06T10:47:34.557976+00:00
-- url     : https://prove2.me/theorems/f10aa7ca-a9eb-4fc0-af32-19d31b78d383
-- title:
--   Courtade–Kumar proof module `CKLaneC.RSC2.S02_Top (subtrees t_021_004)` (transplant)
-- statement:
--   Verbatim transplant of the Lean module `CKLaneC.RSC2.S02_Top (subtrees t_021_004)` of the machine-checked proof of the general Courtade–Kumar theorem (the most informative Boolean function conjecture), so that the complete proof can be verified on this platform.
--
--   It is the original source with only two mechanical changes. Imports of project modules are redirected to their transplanted bundles `Definitions.Def_CK_*`. Declarations that already exist in earlier platform definition bundles of this mission are removed, and those bundles are imported instead, so every constant keeps a single platform identity.
--
--   The module contains both definitions and the lemmas proved alongside them in the source. They are kept together so the transplant stays faithful and every proof is re-checked by the server.
--
--   Source: Z. Chen, A. Gohari, A. Javanmard, H. Lin, V. Mirrokni, C. Nair, D. P. Woodruff, *A Proof of the Most Informative Boolean Function Conjecture*, arXiv:2609.24931 (2026). Lean development: https://github.com/dpwoodru/general-courtade-kumar-lean (Apache-2.0), module `CKLaneC.RSC2.S02_Top (subtrees t_021_004)` from release v1.0 (`sources_v3.tar.zst`).
-- source:
--   arXiv:2609.24931; https://github.com/dpwoodru/general-courtade-kumar-lean release v1.0, module CKLaneC.RSC2.S02_Top (subtrees t_021_004) (browse copy where available: https://github.com/dpwoodru/general-courtade-kumar-lean/blob/04b6fc3f75b10c3c43702a883ddf888b0608a9a0/browse/CKLaneC/RSC2/S02_Top (subtrees t_021_004).lean)

import Definitions.hex_b1.hex_a6.Def_CK_CKLaneC_RSCell_RegionI
import Definitions.hex_b0.hex_3b.Def_CK_CKLaneC_RSC2_S02_Top_q00_t021_t003
import Definitions.hex_79.hex_dd.Def_CK_CKLaneC_RSC2_S02_0076

/-! RA-stat cover: subtree of the root assembly of CKLaneC.RSC2.S02_Top (split by rsc2tree.py; term verbatim). -/

namespace CKLaneC.RSC2.S02_Top
open CKLaneC.RSCell

theorem t_021_004 : RegionPosI 2814749767106560 3377699720527872 13835058055282163712 18446744073709551616 3458764513820540928 4611686018427387904 :=
  (RegionPosI.split_s 4035225266123964416 CKLaneC.RSC2.S02_Top.t_021_003 CKLaneC.RSC2.S02_0076.region)

end CKLaneC.RSC2.S02_Top


