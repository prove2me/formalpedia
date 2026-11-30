-- Prove2me | Definitions.hex_1f.hex_cf.Def_CK_CKLaneC_RSC2_BB_Top_t001
-- name    : CK_CKLaneC_RSC2_BB_Top_t001
-- status  : Definition
-- author  : @tianyipeng
-- created : 2026-10-06T21:01:43.183589+00:00
-- url     : https://prove2.me/theorems/1fcf2c29-2e8e-4970-9892-61fce72f99c1
-- title:
--   Courtade–Kumar proof module `CKLaneC.RSC2.BB_Top (subtrees t_001)` (transplant)
-- statement:
--   Verbatim transplant of the Lean module `CKLaneC.RSC2.BB_Top (subtrees t_001)` of the machine-checked proof of the general Courtade–Kumar theorem (the most informative Boolean function conjecture), so that the complete proof can be verified on this platform.
--
--   It is the original source with only two mechanical changes. Imports of project modules are redirected to their transplanted bundles `Definitions.Def_CK_*`. Declarations that already exist in earlier platform definition bundles of this mission are removed, and those bundles are imported instead, so every constant keeps a single platform identity.
--
--   The module contains both definitions and the lemmas proved alongside them in the source. They are kept together so the transplant stays faithful and every proof is re-checked by the server.
--
--   Source: Z. Chen, A. Gohari, A. Javanmard, H. Lin, V. Mirrokni, C. Nair, D. P. Woodruff, *A Proof of the Most Informative Boolean Function Conjecture*, arXiv:2609.24931 (2026). Lean development: https://github.com/dpwoodru/general-courtade-kumar-lean (Apache-2.0), module `CKLaneC.RSC2.BB_Top (subtrees t_001)` from release v1.0 (`sources_v3.tar.zst`).
-- source:
--   arXiv:2609.24931; https://github.com/dpwoodru/general-courtade-kumar-lean release v1.0, module CKLaneC.RSC2.BB_Top (subtrees t_001) (browse copy where available: https://github.com/dpwoodru/general-courtade-kumar-lean/blob/04b6fc3f75b10c3c43702a883ddf888b0608a9a0/browse/CKLaneC/RSC2/BB_Top (subtrees t_001).lean)

import Definitions.hex_b1.hex_a6.Def_CK_CKLaneC_RSCell_RegionI
import Definitions.hex_0a.hex_26.Def_CK_CKLaneC_RSC2_BB_0003
import Definitions.hex_20.hex_e7.Def_CK_CKLaneC_RSC2_BB_0004
import Definitions.hex_8b.hex_a4.Def_CK_CKLaneC_RSC2_BB_0005

/-! RA-stat cover: subtree of the root assembly of CKLaneC.RSC2.BB_Top (split by rsc2tree.py; term verbatim). -/

namespace CKLaneC.RSC2.BB_Top
open CKLaneC.RSCell

theorem t_001 : RegionPosI 4611686018427387904 5188146770730811392 2305843009213693952 4611686018427387904 2305843009213693952 6341068275337658368 :=
  (RegionPosI.split_s 4323455642275676160 (RegionPosI.split_b 4899916394579099648 CKLaneC.RSC2.BB_0003.region CKLaneC.RSC2.BB_0004.region) CKLaneC.RSC2.BB_0005.region)

end CKLaneC.RSC2.BB_Top


