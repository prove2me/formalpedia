-- Prove2me | Definitions.hex_14.hex_0d.Def_CK_CKLaneC3_CompactSlice53
-- name    : CK_CKLaneC3_CompactSlice53
-- status  : Definition
-- author  : @tianyipeng
-- created : 2026-10-06T17:41:39.02178+00:00
-- url     : https://prove2.me/theorems/140d307b-83da-4ecd-bdb4-01e9863a5cb1
-- title:
--   Courtade–Kumar proof module `CKLaneC3.CompactSlice53` (transplant)
-- statement:
--   Verbatim transplant of the Lean module `CKLaneC3.CompactSlice53` of the machine-checked proof of the general Courtade–Kumar theorem (the most informative Boolean function conjecture), so that the complete proof can be verified on this platform.
--
--   It is the original source with only two mechanical changes. Imports of project modules are redirected to their transplanted bundles `Definitions.Def_CK_*`. Declarations that already exist in earlier platform definition bundles of this mission are removed, and those bundles are imported instead, so every constant keeps a single platform identity.
--
--   The module contains both definitions and the lemmas proved alongside them in the source. They are kept together so the transplant stays faithful and every proof is re-checked by the server.
--
--   Source: Z. Chen, A. Gohari, A. Javanmard, H. Lin, V. Mirrokni, C. Nair, D. P. Woodruff, *A Proof of the Most Informative Boolean Function Conjecture*, arXiv:2609.24931 (2026). Lean development: https://github.com/dpwoodru/general-courtade-kumar-lean (Apache-2.0), module `CKLaneC3.CompactSlice53` from release v1.0 (`sources_v3.tar.zst`).
-- source:
--   arXiv:2609.24931; https://github.com/dpwoodru/general-courtade-kumar-lean release v1.0, module CKLaneC3.CompactSlice53 (browse copy where available: https://github.com/dpwoodru/general-courtade-kumar-lean/blob/04b6fc3f75b10c3c43702a883ddf888b0608a9a0/browse/CKLaneC3/CompactSlice53.lean)

import Definitions.hex_be.hex_1b.Def_CK_CKLaneC3_CompactBatch53
import Definitions.hex_f6.hex_ae.Def_CK_CKLaneC3_CompactTreeA

-- ===== source module CKLaneC3.CompactSlice53 =====
section

/-! Lane C3: leaf rectangles of CompactBatch53 = slice 53 of the tree leaves (generated). -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace CKLaneC3.CompactSlice53
open CKLaneC3.CompactCover

theorem slice_eq : CompactBatch53.tags.map tagRect = CompactTreeA.rects53 := by
  decide +kernel

end CKLaneC3.CompactSlice53

end


