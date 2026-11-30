-- Prove2me | Definitions.hex_48.hex_75.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DualOperatorCommutesLie
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DualOperatorCommutesLie
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-29T18:03:37.986743+00:00
-- url     : https://prove2.me/theorems/4875fb33-d932-51bf-afb4-0ef48bbb7d3a
-- title:
--   Dual Operator Commutes Lie
-- statement:
--   Definitions and structural lemmas for Dual Operator Commutes Lie, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DualOperatorCommutesLie.lean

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
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Real PositivityTheory.RgBcC.RealD GlobalTheory.CompanionTheory.RealCount GlobalTheory.CompanionTheory.RealCountG
namespace GlobalTheory.CompanionTheory.RealCountG.DualComm
variable {n : ℕ}
end GlobalTheory.CompanionTheory.RealCountG.DualComm


