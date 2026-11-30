-- Prove2me | Definitions.hex_4b.hex_6d.Def_CK_CKLaneN1_DBShard_D07
-- name    : CK_CKLaneN1_DBShard_D07
-- status  : Definition
-- author  : @tianyipeng
-- created : 2026-10-04T10:13:30.090355+00:00
-- url     : https://prove2.me/theorems/4b6dc557-49cb-49f2-ad4b-29b7d438f372
-- title:
--   Courtade–Kumar proof module `CKLaneN1.DBShard.D07` (transplant)
-- statement:
--   Verbatim transplant of the Lean module `CKLaneN1.DBShard.D07` of the machine-checked proof of the general Courtade–Kumar theorem (the most informative Boolean function conjecture), so that the complete proof can be verified on this platform.
--
--   It is the original source with only two mechanical changes. Imports of project modules are redirected to their transplanted bundles `Definitions.Def_CK_*`. Declarations that already exist in earlier platform definition bundles of this mission are removed, and those bundles are imported instead, so every constant keeps a single platform identity.
--
--   The module contains both definitions and the lemmas proved alongside them in the source. They are kept together so the transplant stays faithful and every proof is re-checked by the server.
--
--   Source: Z. Chen, A. Gohari, A. Javanmard, H. Lin, V. Mirrokni, C. Nair, D. P. Woodruff, *A Proof of the Most Informative Boolean Function Conjecture*, arXiv:2609.24931 (2026). Lean development: https://github.com/dpwoodru/general-courtade-kumar-lean (Apache-2.0), module `CKLaneN1.DBShard.D07` from release v1.0 (`sources_v3.tar.zst`).
-- source:
--   arXiv:2609.24931; https://github.com/dpwoodru/general-courtade-kumar-lean release v1.0, module CKLaneN1.DBShard.D07 (browse copy where available: https://github.com/dpwoodru/general-courtade-kumar-lean/blob/04b6fc3f75b10c3c43702a883ddf888b0608a9a0/browse/CKLaneN1/DBShard/D07.lean)

import Definitions.hex_4a.hex_27.Def_CK_CKLaneN1_DBTree

-- ===== source module CKLaneN1.DBShard.D07 =====
section

/-! Kernel check of archived dbTree leaves [280, 320). -/

namespace CKLaneN1.DBShard

theorem D07 : ((dbTree.leaves.drop 280).take 40).all
    (fun q => dbLeafOK q.1 q.2) = true := by decide +kernel

end CKLaneN1.DBShard

end


