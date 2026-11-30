-- Prove2me | Definitions.hex_02.hex_da.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RightDerivativeCalculusHolds
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RightDerivativeCalculusHolds
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T16:59:48.189767+00:00
-- url     : https://prove2.me/theorems/02da788d-a3c9-5371-a095-829bc3c63652
-- title:
--   Right Derivative Calculus Holds
-- statement:
--   Definitions and structural lemmas for Right Derivative Calculus Holds, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RightDerivativeCalculusHolds.lean

import Mathlib
import Definitions.hex_ea.hex_a4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitaryMemGLs
import Definitions.hex_ac.hex_85.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousOnFderivApply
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
open scoped ContDiff ComplexConjugate
namespace GlobalTheory.CompanionTheory.RCalc
open PositivityTheory.RgTw (Mat G)
open PositivityTheory.RgBcC
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
end GlobalTheory.CompanionTheory.RCalc


