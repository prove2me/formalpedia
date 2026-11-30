-- Prove2me | Definitions.hex_8e.hex_44.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContDiffMulRight
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContDiffMulRight
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T16:45:55.148168+00:00
-- url     : https://prove2.me/theorems/8e4416fb-b8a9-5072-8269-34734e27f375
-- title:
--   Cont Diff Mul Right
-- statement:
--   Definitions and structural lemmas for Cont Diff Mul Right, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ContDiffMulRight.lean

import Mathlib
import Definitions.hex_73.hex_47.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_SymZeroCommFrame
import Definitions.hex_30.hex_23.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GelfandOperatorsCommuteStatement
import Definitions.hex_8b.hex_18.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GelfandOperatorNormalStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open scoped ContDiff
namespace GlobalTheory.CompanionTheory.GelFlagPf
open PositivityTheory.RgBcC
open PositivityTheory.RgTw (Mat G)
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {n : ℕ}
end GlobalTheory.CompanionTheory.GelFlagPf


