-- Prove2me | Definitions.hex_09.hex_3d.Def_CK_CKLaneC3_CompactSlice10
-- name    : CK_CKLaneC3_CompactSlice10
-- status  : Definition
-- author  : @tianyipeng
-- created : 2026-10-06T15:25:42.880833+00:00
-- url     : https://prove2.me/theorems/093dde1b-05d8-48c4-bc23-c1d92286305e
-- title:
--   Courtade–Kumar proof module `CKLaneC3.CompactSlice10` (transplant)
-- statement:
--   Verbatim transplant of the Lean module `CKLaneC3.CompactSlice10` of the machine-checked proof of the general Courtade–Kumar theorem (the most informative Boolean function conjecture), so that the complete proof can be verified on this platform.
--
--   It is the original source with only two mechanical changes. Imports of project modules are redirected to their transplanted bundles `Definitions.Def_CK_*`. Declarations that already exist in earlier platform definition bundles of this mission are removed, and those bundles are imported instead, so every constant keeps a single platform identity.
--
--   The module contains both definitions and the lemmas proved alongside them in the source. They are kept together so the transplant stays faithful and every proof is re-checked by the server.
--
--   Source: Z. Chen, A. Gohari, A. Javanmard, H. Lin, V. Mirrokni, C. Nair, D. P. Woodruff, *A Proof of the Most Informative Boolean Function Conjecture*, arXiv:2609.24931 (2026). Lean development: https://github.com/dpwoodru/general-courtade-kumar-lean (Apache-2.0), module `CKLaneC3.CompactSlice10` from release v1.0 (`sources_v3.tar.zst`).
-- source:
--   arXiv:2609.24931; https://github.com/dpwoodru/general-courtade-kumar-lean release v1.0, module CKLaneC3.CompactSlice10 (browse copy where available: https://github.com/dpwoodru/general-courtade-kumar-lean/blob/04b6fc3f75b10c3c43702a883ddf888b0608a9a0/browse/CKLaneC3/CompactSlice10.lean)

import Definitions.hex_47.hex_c5.Def_CK_CKLaneC3_CompactBatch10
import Definitions.hex_f6.hex_ae.Def_CK_CKLaneC3_CompactTreeA

-- ===== source module CKLaneC3.CompactSlice10 =====
section

/-! Lane C3: leaf rectangles of CompactBatch10 = slice 10 of the tree leaves (generated). -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace CKLaneC3.CompactSlice10
open CKLaneC3.CompactCover

theorem slice_eq : CompactBatch10.tags.map tagRect = CompactTreeA.rects10 := by
  decide +kernel

end CKLaneC3.CompactSlice10

end


