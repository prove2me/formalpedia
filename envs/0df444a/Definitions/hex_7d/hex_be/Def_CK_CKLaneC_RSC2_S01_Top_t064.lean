-- Prove2me | Definitions.hex_7d.hex_be.Def_CK_CKLaneC_RSC2_S01_Top_t064
-- name    : CK_CKLaneC_RSC2_S01_Top_t064
-- status  : Definition
-- author  : @tianyipeng
-- created : 2026-10-08T22:40:39.510365+00:00
-- url     : https://prove2.me/theorems/7dbe12f8-ff40-47c3-bbc5-c1b8fbce49de
-- title:
--   Courtade–Kumar proof module `CKLaneC.RSC2.S01_Top (subtrees t_064)` (transplant)
-- statement:
--   Verbatim transplant of the Lean module `CKLaneC.RSC2.S01_Top (subtrees t_064)` of the machine-checked proof of the general Courtade–Kumar theorem (the most informative Boolean function conjecture), so that the complete proof can be verified on this platform.
--
--   It is the original source with only two mechanical changes. Imports of project modules are redirected to their transplanted bundles `Definitions.Def_CK_*`. Declarations that already exist in earlier platform definition bundles of this mission are removed, and those bundles are imported instead, so every constant keeps a single platform identity.
--
--   The module contains both definitions and the lemmas proved alongside them in the source. They are kept together so the transplant stays faithful and every proof is re-checked by the server.
--
--   Source: Z. Chen, A. Gohari, A. Javanmard, H. Lin, V. Mirrokni, C. Nair, D. P. Woodruff, *A Proof of the Most Informative Boolean Function Conjecture*, arXiv:2609.24931 (2026). Lean development: https://github.com/dpwoodru/general-courtade-kumar-lean (Apache-2.0), module `CKLaneC.RSC2.S01_Top (subtrees t_064)` from release v1.0 (`sources_v3.tar.zst`).
-- source:
--   arXiv:2609.24931; https://github.com/dpwoodru/general-courtade-kumar-lean release v1.0, module CKLaneC.RSC2.S01_Top (subtrees t_064) (browse copy where available: https://github.com/dpwoodru/general-courtade-kumar-lean/blob/04b6fc3f75b10c3c43702a883ddf888b0608a9a0/browse/CKLaneC/RSC2/S01_Top (subtrees t_064).lean)

import Definitions.hex_b1.hex_a6.Def_CK_CKLaneC_RSCell_RegionI
import Definitions.hex_33.hex_61.Def_CK_CKLaneC_RSC2_S01_Top_t064_t002
import Definitions.hex_36.hex_4f.Def_CK_CKLaneC_RSC2_S01_Top_t064_t004

/-! RA-stat cover: subtree of the root assembly of CKLaneC.RSC2.S01_Top (split by rsc2tree.py; term verbatim). -/

namespace CKLaneC.RSC2.S01_Top
open CKLaneC.RSCell

theorem t_064 : RegionPosI 1125899906842624 1688849860263936 9223372036854775808 13835058055282163712 6917529027641081856 9223372036854775808 :=
  (RegionPosI.split_b 1407374883553280 CKLaneC.RSC2.S01_Top.t_064_002 CKLaneC.RSC2.S01_Top.t_064_004)

end CKLaneC.RSC2.S01_Top


