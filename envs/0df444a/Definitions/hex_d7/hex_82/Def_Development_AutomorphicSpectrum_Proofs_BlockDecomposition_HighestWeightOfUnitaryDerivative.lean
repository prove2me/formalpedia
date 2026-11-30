-- Prove2me | Definitions.hex_d7.hex_82.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HighestWeightOfUnitaryDerivative
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HighestWeightOfUnitaryDerivative
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-29T18:03:03.972236+00:00
-- url     : https://prove2.me/theorems/d782bfd5-6d66-53bd-b117-938c511f6d16
-- title:
--   Highest Weight Of Unitary Derivative
-- statement:
--   Definitions and structural lemmas for Highest Weight Of Unitary Derivative, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HighestWeightOfUnitaryDerivative.lean

import Mathlib
import Definitions.hex_ec.hex_3e.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_RealDescent_RealLeviDescent_HighestVectorsRegularLine
import Definitions.hex_9d.hex_1d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WtRInjective
import Definitions.hex_da.hex_80.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SumMemOfStable
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Finset
open scoped InnerProductSpace
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Real PositivityTheory.RgBcC.RealD GlobalTheory.CompanionTheory.RealCount GlobalTheory.CompanionTheory.RealCountG GlobalTheory.CompanionTheory.RealCount.InjHw
namespace GlobalTheory.CompanionTheory.RealCountG.WtInt
variable {n : ℕ}
end GlobalTheory.CompanionTheory.RealCountG.WtInt


