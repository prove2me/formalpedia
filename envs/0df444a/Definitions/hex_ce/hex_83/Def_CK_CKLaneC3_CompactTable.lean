-- Prove2me | Definitions.hex_ce.hex_83.Def_CK_CKLaneC3_CompactTable
-- name    : CK_CKLaneC3_CompactTable
-- status  : Definition
-- author  : @tianyipeng
-- created : 2026-10-07T21:10:18.031995+00:00
-- url     : https://prove2.me/theorems/ce83a1d5-8506-430f-88db-36d681742d28
-- title:
--   Courtade–Kumar proof module `CKLaneC3.CompactTable` (transplant)
-- statement:
--   Verbatim transplant of the Lean module `CKLaneC3.CompactTable` of the machine-checked proof of the general Courtade–Kumar theorem (the most informative Boolean function conjecture), so that the complete proof can be verified on this platform.
--
--   It is the original source with only two mechanical changes. Imports of project modules are redirected to their transplanted bundles `Definitions.Def_CK_*`. Declarations that already exist in earlier platform definition bundles of this mission are removed, and those bundles are imported instead, so every constant keeps a single platform identity.
--
--   The module contains both definitions and the lemmas proved alongside them in the source. They are kept together so the transplant stays faithful and every proof is re-checked by the server.
--
--   Source: Z. Chen, A. Gohari, A. Javanmard, H. Lin, V. Mirrokni, C. Nair, D. P. Woodruff, *A Proof of the Most Informative Boolean Function Conjecture*, arXiv:2609.24931 (2026). Lean development: https://github.com/dpwoodru/general-courtade-kumar-lean (Apache-2.0), module `CKLaneC3.CompactTable` from release v1.0 (`sources_v3.tar.zst`).
-- source:
--   arXiv:2609.24931; https://github.com/dpwoodru/general-courtade-kumar-lean release v1.0, module CKLaneC3.CompactTable (browse copy where available: https://github.com/dpwoodru/general-courtade-kumar-lean/blob/04b6fc3f75b10c3c43702a883ddf888b0608a9a0/browse/CKLaneC3/CompactTable.lean)

import Definitions.hex_78.hex_03.Def_CK_CKLaneC3_CompactTable_q01

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0
namespace CKLaneC3.CompactTable
open CKLaneC3.SlopeTable CKLaneC3.SlopeChain
open CKLaneC3
theorem T_valid : TableValid T := by
  intro c hc p hp
  exact List.all_eq_true.mp (List.all_eq_true.mp T_all c hc) p hp

end CKLaneC3.CompactTable


