-- Prove2me | Definitions.hex_6f.hex_a9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EnergyIdentityOfLengthFunction
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EnergyIdentityOfLengthFunction
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T15:26:08.26108+00:00
-- url     : https://prove2.me/theorems/6fa94fc2-f71c-5cd1-886b-7c5d8bd854e1
-- title:
--   Energy Identity Of Length Function
-- statement:
--   Definitions and structural lemmas for Energy Identity Of Length Function, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/EnergyIdentityOfLengthFunction.lean

import Mathlib
import Definitions.hex_bd.hex_b7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Rr
import Definitions.hex_c7.hex_92.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EqZeroOfDerivLeMul
import Definitions.hex_b9.hex_b2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SmoothTimeRightDerivativesCommute
import Definitions.hex_68.hex_ff.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EnergyEstimateOfLengthFunctionStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Finset
open scoped ContDiff ComplexConjugate InnerProductSpace
open PositivityTheory.RgBcC GlobalTheory.CompanionTheory.WaveSpd
open PositivityTheory.RgTw (Mat G)
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
namespace GlobalTheory.CompanionTheory.WaveSpd.Vanish
variable {n : ℕ} {W : Type} [NormedAddCommGroup W]
end GlobalTheory.CompanionTheory.WaveSpd.Vanish


