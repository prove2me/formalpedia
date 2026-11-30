-- Prove2me | Definitions.hex_d2.hex_0b.Def_CK_CKLaneC_RSC2_S07_Top_t024_t005
-- name    : CK_CKLaneC_RSC2_S07_Top_t024_t005
-- status  : Definition
-- author  : @tianyipeng
-- created : 2026-10-09T08:59:40.046305+00:00
-- url     : https://prove2.me/theorems/d20be409-3beb-4ca0-a834-e00ede9a2789
-- title:
--   Courtade–Kumar proof module `CKLaneC.RSC2.S07_Top (subtrees t_024_005)` (transplant)
-- statement:
--   Verbatim transplant of the Lean module `CKLaneC.RSC2.S07_Top (subtrees t_024_005)` of the machine-checked proof of the general Courtade–Kumar theorem (the most informative Boolean function conjecture), so that the complete proof can be verified on this platform.
--
--   It is the original source with only two mechanical changes. Imports of project modules are redirected to their transplanted bundles `Definitions.Def_CK_*`. Declarations that already exist in earlier platform definition bundles of this mission are removed, and those bundles are imported instead, so every constant keeps a single platform identity.
--
--   The module contains both definitions and the lemmas proved alongside them in the source. They are kept together so the transplant stays faithful and every proof is re-checked by the server.
--
--   Source: Z. Chen, A. Gohari, A. Javanmard, H. Lin, V. Mirrokni, C. Nair, D. P. Woodruff, *A Proof of the Most Informative Boolean Function Conjecture*, arXiv:2609.24931 (2026). Lean development: https://github.com/dpwoodru/general-courtade-kumar-lean (Apache-2.0), module `CKLaneC.RSC2.S07_Top (subtrees t_024_005)` from release v1.0 (`sources_v3.tar.zst`).
-- source:
--   arXiv:2609.24931; https://github.com/dpwoodru/general-courtade-kumar-lean release v1.0, module CKLaneC.RSC2.S07_Top (subtrees t_024_005) (browse copy where available: https://github.com/dpwoodru/general-courtade-kumar-lean/blob/04b6fc3f75b10c3c43702a883ddf888b0608a9a0/browse/CKLaneC/RSC2/S07_Top (subtrees t_024_005).lean)

import Definitions.hex_b1.hex_a6.Def_CK_CKLaneC_RSCell_RegionI
import Definitions.hex_97.hex_61.Def_CK_CKLaneC_RSC2_S07_Top_t024_t003
import Definitions.hex_d6.hex_cc.Def_CK_CKLaneC_RSC2_S07_Top_t024_t004

/-! RA-stat cover: subtree of the root assembly of CKLaneC.RSC2.S07_Top (split by rsc2tree.py; term verbatim). -/

namespace CKLaneC.RSC2.S07_Top
open CKLaneC.RSCell

theorem t_024_005 : RegionPosI 72057594037927936 144115188075855872 13835058055282163712 18446744073709551616 13835058055282163712 18446744073709551616 :=
  (RegionPosI.split_b 108086391056891904 CKLaneC.RSC2.S07_Top.t_024_003 CKLaneC.RSC2.S07_Top.t_024_004)

end CKLaneC.RSC2.S07_Top


