-- Prove2me | Definitions.hex_9f.hex_fa.Def_CK_CKLaneC_RSC2_S01_Top_t020_t000
-- name    : CK_CKLaneC_RSC2_S01_Top_t020_t000
-- status  : Definition
-- author  : @tianyipeng
-- created : 2026-10-07T22:09:49.543983+00:00
-- url     : https://prove2.me/theorems/9ffa0549-a5a3-4181-a01d-91c0730167bf
-- title:
--   Courtade–Kumar proof module `CKLaneC.RSC2.S01_Top (subtrees t_020_000)` (transplant)
-- statement:
--   Verbatim transplant of the Lean module `CKLaneC.RSC2.S01_Top (subtrees t_020_000)` of the machine-checked proof of the general Courtade–Kumar theorem (the most informative Boolean function conjecture), so that the complete proof can be verified on this platform.
--
--   It is the original source with only two mechanical changes. Imports of project modules are redirected to their transplanted bundles `Definitions.Def_CK_*`. Declarations that already exist in earlier platform definition bundles of this mission are removed, and those bundles are imported instead, so every constant keeps a single platform identity.
--
--   The module contains both definitions and the lemmas proved alongside them in the source. They are kept together so the transplant stays faithful and every proof is re-checked by the server.
--
--   Source: Z. Chen, A. Gohari, A. Javanmard, H. Lin, V. Mirrokni, C. Nair, D. P. Woodruff, *A Proof of the Most Informative Boolean Function Conjecture*, arXiv:2609.24931 (2026). Lean development: https://github.com/dpwoodru/general-courtade-kumar-lean (Apache-2.0), module `CKLaneC.RSC2.S01_Top (subtrees t_020_000)` from release v1.0 (`sources_v3.tar.zst`).
-- source:
--   arXiv:2609.24931; https://github.com/dpwoodru/general-courtade-kumar-lean release v1.0, module CKLaneC.RSC2.S01_Top (subtrees t_020_000) (browse copy where available: https://github.com/dpwoodru/general-courtade-kumar-lean/blob/04b6fc3f75b10c3c43702a883ddf888b0608a9a0/browse/CKLaneC/RSC2/S01_Top (subtrees t_020_000).lean)

import Definitions.hex_b1.hex_a6.Def_CK_CKLaneC_RSCell_RegionI
import Definitions.hex_5b.hex_fe.Def_CK_CKLaneC_RSC2_S01_0064
import Definitions.hex_24.hex_30.Def_CK_CKLaneC_RSC2_S01_0065

/-! RA-stat cover: subtree of the root assembly of CKLaneC.RSC2.S01_Top (split by rsc2tree.py; term verbatim). -/

namespace CKLaneC.RSC2.S01_Top
open CKLaneC.RSCell

theorem t_020_000 : RegionPosI 1688849860263936 1970324836974592 0 4611686018427387904 3458764513820540928 4611686018427387904 :=
  (RegionPosI.split_s 4035225266123964416 CKLaneC.RSC2.S01_0064.region CKLaneC.RSC2.S01_0065.region)

end CKLaneC.RSC2.S01_Top


