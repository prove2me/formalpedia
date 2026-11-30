-- Prove2me | Definitions.hex_23.hex_e9.Def_CK_CKLaneC_RSC2_S07_Top_t005_t001
-- name    : CK_CKLaneC_RSC2_S07_Top_t005_t001
-- status  : Definition
-- author  : @tianyipeng
-- created : 2026-10-09T11:39:58.765089+00:00
-- url     : https://prove2.me/theorems/23e97215-f36e-41bb-ae90-6191ff1a5734
-- title:
--   Courtade–Kumar proof module `CKLaneC.RSC2.S07_Top (subtrees t_005_001)` (transplant)
-- statement:
--   Verbatim transplant of the Lean module `CKLaneC.RSC2.S07_Top (subtrees t_005_001)` of the machine-checked proof of the general Courtade–Kumar theorem (the most informative Boolean function conjecture), so that the complete proof can be verified on this platform.
--
--   It is the original source with only two mechanical changes. Imports of project modules are redirected to their transplanted bundles `Definitions.Def_CK_*`. Declarations that already exist in earlier platform definition bundles of this mission are removed, and those bundles are imported instead, so every constant keeps a single platform identity.
--
--   The module contains both definitions and the lemmas proved alongside them in the source. They are kept together so the transplant stays faithful and every proof is re-checked by the server.
--
--   Source: Z. Chen, A. Gohari, A. Javanmard, H. Lin, V. Mirrokni, C. Nair, D. P. Woodruff, *A Proof of the Most Informative Boolean Function Conjecture*, arXiv:2609.24931 (2026). Lean development: https://github.com/dpwoodru/general-courtade-kumar-lean (Apache-2.0), module `CKLaneC.RSC2.S07_Top (subtrees t_005_001)` from release v1.0 (`sources_v3.tar.zst`).
-- source:
--   arXiv:2609.24931; https://github.com/dpwoodru/general-courtade-kumar-lean release v1.0, module CKLaneC.RSC2.S07_Top (subtrees t_005_001) (browse copy where available: https://github.com/dpwoodru/general-courtade-kumar-lean/blob/04b6fc3f75b10c3c43702a883ddf888b0608a9a0/browse/CKLaneC/RSC2/S07_Top (subtrees t_005_001).lean)

import Definitions.hex_b1.hex_a6.Def_CK_CKLaneC_RSCell_RegionI
import Definitions.hex_06.hex_88.Def_CK_CKLaneC_RSC2_S07_Top_t005_t000
import Definitions.hex_6a.hex_32.Def_CK_CKLaneC_RSC2_S07_0018

/-! RA-stat cover: subtree of the root assembly of CKLaneC.RSC2.S07_Top (split by rsc2tree.py; term verbatim). -/

namespace CKLaneC.RSC2.S07_Top
open CKLaneC.RSCell

theorem t_005_001 : RegionPosI 72057594037927936 144115188075855872 0 4611686018427387904 3458764513820540928 4611686018427387904 :=
  (RegionPosI.split_b 108086391056891904 CKLaneC.RSC2.S07_Top.t_005_000 CKLaneC.RSC2.S07_0018.region)

end CKLaneC.RSC2.S07_Top


