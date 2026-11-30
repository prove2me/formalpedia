-- Prove2me | Definitions.hex_37.hex_f2.Def_CK_CKLaneC_RSC2_S07_Top_t014
-- name    : CK_CKLaneC_RSC2_S07_Top_t014
-- status  : Definition
-- author  : @tianyipeng
-- created : 2026-10-11T07:56:48.97822+00:00
-- url     : https://prove2.me/theorems/37f27fee-eebe-4033-9043-8544e3d082e8
-- title:
--   Courtade–Kumar proof module `CKLaneC.RSC2.S07_Top (subtrees t_014)` (transplant)
-- statement:
--   Verbatim transplant of the Lean module `CKLaneC.RSC2.S07_Top (subtrees t_014)` of the machine-checked proof of the general Courtade–Kumar theorem (the most informative Boolean function conjecture), so that the complete proof can be verified on this platform.
--
--   It is the original source with only two mechanical changes. Imports of project modules are redirected to their transplanted bundles `Definitions.Def_CK_*`. Declarations that already exist in earlier platform definition bundles of this mission are removed, and those bundles are imported instead, so every constant keeps a single platform identity.
--
--   The module contains both definitions and the lemmas proved alongside them in the source. They are kept together so the transplant stays faithful and every proof is re-checked by the server.
--
--   Source: Z. Chen, A. Gohari, A. Javanmard, H. Lin, V. Mirrokni, C. Nair, D. P. Woodruff, *A Proof of the Most Informative Boolean Function Conjecture*, arXiv:2609.24931 (2026). Lean development: https://github.com/dpwoodru/general-courtade-kumar-lean (Apache-2.0), module `CKLaneC.RSC2.S07_Top (subtrees t_014)` from release v1.0 (`sources_v3.tar.zst`).
-- source:
--   arXiv:2609.24931; https://github.com/dpwoodru/general-courtade-kumar-lean release v1.0, module CKLaneC.RSC2.S07_Top (subtrees t_014) (browse copy where available: https://github.com/dpwoodru/general-courtade-kumar-lean/blob/04b6fc3f75b10c3c43702a883ddf888b0608a9a0/browse/CKLaneC/RSC2/S07_Top (subtrees t_014).lean)

import Definitions.hex_b1.hex_a6.Def_CK_CKLaneC_RSCell_RegionI
import Definitions.hex_a8.hex_a3.Def_CK_CKLaneC_RSC2_S07_Top_t004
import Definitions.hex_3e.hex_95.Def_CK_CKLaneC_RSC2_S07_Top_t013

/-! RA-stat cover: subtree of the root assembly of CKLaneC.RSC2.S07_Top (split by rsc2tree.py; term verbatim). -/

namespace CKLaneC.RSC2.S07_Top
open CKLaneC.RSCell

theorem t_014 : RegionPosI 72057594037927936 144115188075855872 0 18446744073709551616 2305843009213693952 6917529027641081856 :=
  (RegionPosI.split_s 3458764513820540928 CKLaneC.RSC2.S07_Top.t_004 CKLaneC.RSC2.S07_Top.t_013)

end CKLaneC.RSC2.S07_Top


