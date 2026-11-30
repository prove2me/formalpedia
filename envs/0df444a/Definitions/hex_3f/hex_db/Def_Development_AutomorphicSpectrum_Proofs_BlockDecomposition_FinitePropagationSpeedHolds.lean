-- Prove2me | Definitions.hex_3f.hex_db.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FinitePropagationSpeedHolds
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FinitePropagationSpeedHolds
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T16:07:36.544434+00:00
-- url     : https://prove2.me/theorems/3fdbe66c-a930-549e-a7bf-d7e38717298f
-- title:
--   Finite Propagation Speed Holds
-- statement:
--   Definitions and structural lemmas for Finite Propagation Speed Holds, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FinitePropagationSpeedHolds.lean

import Mathlib
import Definitions.hex_bd.hex_b7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Rr
import Definitions.hex_2b.hex_3e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TranslatedLengthBoundedDerivativeStatement
import Definitions.hex_21.hex_1d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SmoothMonotoneCutoffExistsStatement
import Definitions.hex_80.hex_83.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegralRrEqZeroStatement
import Definitions.hex_7c.hex_0b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WaveTimeReversalStatement
import Definitions.hex_60.hex_c6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CasimirRightLaplacianFormulaStatement
import Definitions.hex_1f.hex_5b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EnergyIdentityOfLengthFunctionStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Finset
open scoped ContDiff ComplexConjugate InnerProductSpace
namespace GlobalTheory.CompanionTheory.WaveSpd
open PositivityTheory.RgBcC
open PositivityTheory.RgTw (Mat G)
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {n : ℕ}
end GlobalTheory.CompanionTheory.WaveSpd


