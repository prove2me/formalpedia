-- Prove2me | Definitions.hex_63.hex_26.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalSectionOpenCell
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalSectionOpenCell
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T16:07:39.562152+00:00
-- url     : https://prove2.me/theorems/6326cd1c-45af-58d9-8046-b620e2e22dee
-- title:
--   Local Section Open Cell
-- statement:
--   Definitions and structural lemmas for Local Section Open Cell, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LocalSectionOpenCell.lean

import Mathlib
import Definitions.hex_c7.hex_39.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EGPgTrueEqLastIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.BZMir GlobalTheory.BZMir.Leib GlobalTheory.RgGu.Leib Topology
open scoped TensorProduct
namespace GlobalTheory.CompanionTheory.BZRes
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
end GlobalTheory.CompanionTheory.BZRes
end


