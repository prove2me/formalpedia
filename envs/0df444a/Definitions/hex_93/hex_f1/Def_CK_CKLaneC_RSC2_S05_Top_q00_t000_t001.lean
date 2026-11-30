-- Prove2me | Definitions.hex_93.hex_f1.Def_CK_CKLaneC_RSC2_S05_Top_q00_t000_t001
-- name    : CK_CKLaneC_RSC2_S05_Top_q00_t000_t001
-- status  : Definition
-- author  : @tianyipeng
-- created : 2026-10-07T12:48:17.437664+00:00
-- url     : https://prove2.me/theorems/93f12202-e8c4-4e60-9d69-ad2cb511106f
-- title:
--   Courtade–Kumar proof module `CKLaneC.RSC2.S05_Top (subtrees t_000_001)` (transplant)
-- statement:
--   Verbatim transplant of the Lean module `CKLaneC.RSC2.S05_Top (subtrees t_000_001)` of the machine-checked proof of the general Courtade–Kumar theorem (the most informative Boolean function conjecture), so that the complete proof can be verified on this platform.
--
--   It is the original source with only two mechanical changes. Imports of project modules are redirected to their transplanted bundles `Definitions.Def_CK_*`. Declarations that already exist in earlier platform definition bundles of this mission are removed, and those bundles are imported instead, so every constant keeps a single platform identity.
--
--   The module contains both definitions and the lemmas proved alongside them in the source. They are kept together so the transplant stays faithful and every proof is re-checked by the server.
--
--   Source: Z. Chen, A. Gohari, A. Javanmard, H. Lin, V. Mirrokni, C. Nair, D. P. Woodruff, *A Proof of the Most Informative Boolean Function Conjecture*, arXiv:2609.24931 (2026). Lean development: https://github.com/dpwoodru/general-courtade-kumar-lean (Apache-2.0), module `CKLaneC.RSC2.S05_Top (subtrees t_000_001)` from release v1.0 (`sources_v3.tar.zst`).
-- source:
--   arXiv:2609.24931; https://github.com/dpwoodru/general-courtade-kumar-lean release v1.0, module CKLaneC.RSC2.S05_Top (subtrees t_000_001) (browse copy where available: https://github.com/dpwoodru/general-courtade-kumar-lean/blob/04b6fc3f75b10c3c43702a883ddf888b0608a9a0/browse/CKLaneC/RSC2/S05_Top (subtrees t_000_001).lean)

import Definitions.hex_b1.hex_a6.Def_CK_CKLaneC_RSCell_RegionI
import Definitions.hex_66.hex_94.Def_CK_CKLaneC_RSC2_S05_Top_q00_t000_t000
import Definitions.hex_02.hex_76.Def_CK_CKLaneC_RSC2_S05_0002

/-! RA-stat cover: subtree of the root assembly of CKLaneC.RSC2.S05_Top (split by rsc2tree.py; term verbatim). -/

namespace CKLaneC.RSC2.S05_Top
open CKLaneC.RSCell

theorem t_000_001 : RegionPosI 18014398509481984 27021597764222976 0 4611686018427387904 2305843009213693952 3458764513820540928 :=
  (RegionPosI.split_b 22517998136852480 CKLaneC.RSC2.S05_Top.t_000_000 CKLaneC.RSC2.S05_0002.region)

end CKLaneC.RSC2.S05_Top


