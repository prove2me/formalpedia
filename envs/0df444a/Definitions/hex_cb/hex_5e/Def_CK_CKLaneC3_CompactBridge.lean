-- Prove2me | Definitions.hex_cb.hex_5e.Def_CK_CKLaneC3_CompactBridge
-- name    : CK_CKLaneC3_CompactBridge
-- status  : Definition
-- author  : @tianyipeng
-- created : 2026-10-08T05:51:43.253727+00:00
-- url     : https://prove2.me/theorems/cb5ec4a1-bf42-4d20-bdb6-b06a391925ed
-- title:
--   Courtade–Kumar proof module `CKLaneC3.CompactBridge` (transplant)
-- statement:
--   Verbatim transplant of the Lean module `CKLaneC3.CompactBridge` of the machine-checked proof of the general Courtade–Kumar theorem (the most informative Boolean function conjecture), so that the complete proof can be verified on this platform.
--
--   It is the original source with only two mechanical changes. Imports of project modules are redirected to their transplanted bundles `Definitions.Def_CK_*`. Declarations that already exist in earlier platform definition bundles of this mission are removed, and those bundles are imported instead, so every constant keeps a single platform identity.
--
--   The module contains both definitions and the lemmas proved alongside them in the source. They are kept together so the transplant stays faithful and every proof is re-checked by the server.
--
--   Source: Z. Chen, A. Gohari, A. Javanmard, H. Lin, V. Mirrokni, C. Nair, D. P. Woodruff, *A Proof of the Most Informative Boolean Function Conjecture*, arXiv:2609.24931 (2026). Lean development: https://github.com/dpwoodru/general-courtade-kumar-lean (Apache-2.0), module `CKLaneC3.CompactBridge` from release v1.0 (`sources_v3.tar.zst`).
-- source:
--   arXiv:2609.24931; https://github.com/dpwoodru/general-courtade-kumar-lean release v1.0, module CKLaneC3.CompactBridge (browse copy where available: https://github.com/dpwoodru/general-courtade-kumar-lean/blob/04b6fc3f75b10c3c43702a883ddf888b0608a9a0/browse/CKLaneC3/CompactBridge.lean)

import Definitions.hex_75.hex_60.Def_CK_CKLaneC3_CompactBridge_q02

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0
namespace CKLaneC3.CompactBridge
open GeneralCK GeneralCK.Certificates
open CKLaneC3.SlopeTable CKLaneC3.SlopeChain CKLaneC3.SlopeChainF
open CKLaneC3
theorem F_valid : FullValid CompactData.T CompactData.F := by
  rw [T_eq, F_eq]; exact CompactFullTable.F_valid

end CKLaneC3.CompactBridge


