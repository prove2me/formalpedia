-- Prove2me | Definitions.hex_17.hex_3f.Def_CK_CKLaneC3_CompactBatch57_q01
-- name    : CK_CKLaneC3_CompactBatch57_q01
-- status  : Definition
-- author  : @tianyipeng
-- created : 2026-10-06T07:39:29.228456+00:00
-- url     : https://prove2.me/theorems/173f94f7-c8d0-48da-aac2-046f26ce0ab4
-- title:
--   Courtade–Kumar proof module `CKLaneC3.CompactBatch57 (piece 2 of 4)` (transplant)
-- statement:
--   Verbatim transplant of the Lean module `CKLaneC3.CompactBatch57 (piece 2 of 4)` of the machine-checked proof of the general Courtade–Kumar theorem (the most informative Boolean function conjecture), so that the complete proof can be verified on this platform.
--
--   It is the original source with only two mechanical changes. Imports of project modules are redirected to their transplanted bundles `Definitions.Def_CK_*`. Declarations that already exist in earlier platform definition bundles of this mission are removed, and those bundles are imported instead, so every constant keeps a single platform identity.
--
--   The module contains both definitions and the lemmas proved alongside them in the source. They are kept together so the transplant stays faithful and every proof is re-checked by the server.
--
--   Source: Z. Chen, A. Gohari, A. Javanmard, H. Lin, V. Mirrokni, C. Nair, D. P. Woodruff, *A Proof of the Most Informative Boolean Function Conjecture*, arXiv:2609.24931 (2026). Lean development: https://github.com/dpwoodru/general-courtade-kumar-lean (Apache-2.0), module `CKLaneC3.CompactBatch57 (piece 2 of 4)` from release v1.0 (`sources_v3.tar.zst`).
-- source:
--   arXiv:2609.24931; https://github.com/dpwoodru/general-courtade-kumar-lean release v1.0, module CKLaneC3.CompactBatch57 (piece 2 of 4) (browse copy where available: https://github.com/dpwoodru/general-courtade-kumar-lean/blob/04b6fc3f75b10c3c43702a883ddf888b0608a9a0/browse/CKLaneC3/CompactBatch57 (piece 2 of 4).lean)

import Definitions.hex_a3.hex_4a.Def_CK_CKLaneC3_CompactBatch57_q01_q02

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0
namespace CKLaneC3.CompactBatch57
open CKLaneC3.CompactCover CKLaneC3.CompactCoverF
theorem g085_ok : tagOKF CompactData.T CompactData.F g085 = true := by decide +kernel

end CKLaneC3.CompactBatch57


