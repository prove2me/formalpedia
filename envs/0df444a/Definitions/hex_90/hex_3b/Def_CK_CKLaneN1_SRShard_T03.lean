-- Prove2me | Definitions.hex_90.hex_3b.Def_CK_CKLaneN1_SRShard_T03
-- name    : CK_CKLaneN1_SRShard_T03
-- status  : Definition
-- author  : @tianyipeng
-- created : 2026-10-05T03:55:43.406551+00:00
-- url     : https://prove2.me/theorems/903bea5b-26c2-4de1-9570-a2211436ba12
-- title:
--   Courtade–Kumar proof module `CKLaneN1.SRShard.T03` (transplant)
-- statement:
--   Verbatim transplant of the Lean module `CKLaneN1.SRShard.T03` of the machine-checked proof of the general Courtade–Kumar theorem (the most informative Boolean function conjecture), so that the complete proof can be verified on this platform.
--
--   It is the original source with only two mechanical changes. Imports of project modules are redirected to their transplanted bundles `Definitions.Def_CK_*`. Declarations that already exist in earlier platform definition bundles of this mission are removed, and those bundles are imported instead, so every constant keeps a single platform identity.
--
--   The module contains both definitions and the lemmas proved alongside them in the source. They are kept together so the transplant stays faithful and every proof is re-checked by the server.
--
--   Source: Z. Chen, A. Gohari, A. Javanmard, H. Lin, V. Mirrokni, C. Nair, D. P. Woodruff, *A Proof of the Most Informative Boolean Function Conjecture*, arXiv:2609.24931 (2026). Lean development: https://github.com/dpwoodru/general-courtade-kumar-lean (Apache-2.0), module `CKLaneN1.SRShard.T03` from release v1.0 (`sources_v3.tar.zst`).
-- source:
--   arXiv:2609.24931; https://github.com/dpwoodru/general-courtade-kumar-lean release v1.0, module CKLaneN1.SRShard.T03 (browse copy where available: https://github.com/dpwoodru/general-courtade-kumar-lean/blob/04b6fc3f75b10c3c43702a883ddf888b0608a9a0/browse/CKLaneN1/SRShard/T03.lean)

import Definitions.hex_61.hex_51.Def_CK_CKLaneN1_SRTrees

-- ===== source module CKLaneN1.SRShard.T03 =====
section

/-! Kernel check of archived centralTree leaves [120, 160). -/

namespace CKLaneN1.SRShard

theorem T03 : ((centralTree.leaves.drop 120).take 40).all
    (fun q => leafOK4 q.1 q.2) = true := by decide +kernel

end CKLaneN1.SRShard

end


