-- Prove2me | Definitions.hex_9c.hex_ac.Def_CK_CKLaneC3_CompactSlice00
-- name    : CK_CKLaneC3_CompactSlice00
-- status  : Definition
-- author  : @tianyipeng
-- created : 2026-10-06T15:13:51.487203+00:00
-- url     : https://prove2.me/theorems/9caced64-a657-43bd-b67a-fd906a22694e
-- title:
--   Courtade–Kumar proof module `CKLaneC3.CompactSlice00` (transplant)
-- statement:
--   Verbatim transplant of the Lean module `CKLaneC3.CompactSlice00` of the machine-checked proof of the general Courtade–Kumar theorem (the most informative Boolean function conjecture), so that the complete proof can be verified on this platform.
--
--   It is the original source with only two mechanical changes. Imports of project modules are redirected to their transplanted bundles `Definitions.Def_CK_*`. Declarations that already exist in earlier platform definition bundles of this mission are removed, and those bundles are imported instead, so every constant keeps a single platform identity.
--
--   The module contains both definitions and the lemmas proved alongside them in the source. They are kept together so the transplant stays faithful and every proof is re-checked by the server.
--
--   Source: Z. Chen, A. Gohari, A. Javanmard, H. Lin, V. Mirrokni, C. Nair, D. P. Woodruff, *A Proof of the Most Informative Boolean Function Conjecture*, arXiv:2609.24931 (2026). Lean development: https://github.com/dpwoodru/general-courtade-kumar-lean (Apache-2.0), module `CKLaneC3.CompactSlice00` from release v1.0 (`sources_v3.tar.zst`).
-- source:
--   arXiv:2609.24931; https://github.com/dpwoodru/general-courtade-kumar-lean release v1.0, module CKLaneC3.CompactSlice00 (browse copy where available: https://github.com/dpwoodru/general-courtade-kumar-lean/blob/04b6fc3f75b10c3c43702a883ddf888b0608a9a0/browse/CKLaneC3/CompactSlice00.lean)

import Definitions.hex_0a.hex_28.Def_CK_CKLaneC3_CompactBatch00
import Definitions.hex_f6.hex_ae.Def_CK_CKLaneC3_CompactTreeA

-- ===== source module CKLaneC3.CompactSlice00 =====
section

/-! Lane C3: leaf rectangles of CompactBatch00 = slice 00 of the tree leaves (generated). -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace CKLaneC3.CompactSlice00
open CKLaneC3.CompactCover

theorem slice_eq : CompactBatch00.tags.map tagRect = CompactTreeA.rects00 := by
  decide +kernel

end CKLaneC3.CompactSlice00

end


