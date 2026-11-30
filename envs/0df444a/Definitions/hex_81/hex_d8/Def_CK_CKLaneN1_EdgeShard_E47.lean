-- Prove2me | Definitions.hex_81.hex_d8.Def_CK_CKLaneN1_EdgeShard_E47
-- name    : CK_CKLaneN1_EdgeShard_E47
-- status  : Definition
-- author  : @tianyipeng
-- created : 2026-09-29T10:52:40.134697+00:00
-- url     : https://prove2.me/theorems/81d89e31-304b-4f5a-8a49-91223f5bd58b
-- title:
--   Courtade–Kumar proof module `CKLaneN1.EdgeShard.E47` (transplant)
-- statement:
--   Verbatim transplant of the Lean module `CKLaneN1.EdgeShard.E47` of the machine-checked proof of the general Courtade–Kumar theorem (the most informative Boolean function conjecture), so that the complete proof can be verified on this platform.
--
--   It is the original source with only two mechanical changes. Imports of project modules are redirected to their transplanted bundles `Definitions.Def_CK_*`. Declarations that already exist in earlier platform definition bundles of this mission are removed, and those bundles are imported instead, so every constant keeps a single platform identity.
--
--   The module contains both definitions and the lemmas proved alongside them in the source. They are kept together so the transplant stays faithful and every proof is re-checked by the server.
--
--   Source: Z. Chen, A. Gohari, A. Javanmard, H. Lin, V. Mirrokni, C. Nair, D. P. Woodruff, *A Proof of the Most Informative Boolean Function Conjecture*, arXiv:2609.24931 (2026). Lean development: https://github.com/dpwoodru/general-courtade-kumar-lean (Apache-2.0), module `CKLaneN1.EdgeShard.E47` from release v1.0 (`sources_v3.tar.zst`).
-- source:
--   arXiv:2609.24931; https://github.com/dpwoodru/general-courtade-kumar-lean release v1.0, module CKLaneN1.EdgeShard.E47 (browse copy where available: https://github.com/dpwoodru/general-courtade-kumar-lean/blob/04b6fc3f75b10c3c43702a883ddf888b0608a9a0/browse/CKLaneN1/EdgeShard/E47.lean)

import Definitions.hex_b7.hex_c4.Def_CK_CKLaneN1_EdgeTree

-- ===== source module CKLaneN1.EdgeShard.E47 =====
section

/-! Kernel check of generated edgeTree leaves [2350, 2400). -/

namespace CKLaneN1.EdgeShard

open CKLaneN1.Edge

theorem E47 : ((edgeTree.leaves.drop 2350).take 50).all
    (fun q => edgeLeafOK (edgeRoot.ofPath q.1) q.2) = true := by decide +kernel

end CKLaneN1.EdgeShard

end


