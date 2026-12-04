-- Prove2me | Definitions.hex_f7.hex_d7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GelfandInvariantCommuteGenerator
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GelfandInvariantCommuteGenerator
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-04T13:20:47.562853+00:00
-- url     : https://prove2.me/theorems/f7d7b228-7404-57a3-a1b3-b58fac6e5ebc
-- title:
--   Gelfand Invariant Commute Generator
-- statement:
--   Definitions and structural lemmas for Gelfand Invariant Commute Generator, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/GelfandInvariantCommuteGenerator.lean

import Mathlib
import Definitions.hex_12.hex_74.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OrderedCechToCatCochainsOneApplyValueAtSubset
import Definitions.hex_ac.hex_16.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_CommuteGelfandInvariantMatrixUnitsOfGlRel
import Theorems.hex_28.hex_ba.Thm_Formalism_FrobeniusOrbits_Final_f1

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset MeasureTheory
open scoped ContDiff ComplexConjugate InnerProductSpace
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Real PositivityTheory.RgBcC.RealD
open PositivityTheory.RgTw (Mat)
open GlobalTheory.CompanionTheory.GLK (e1 e2 f1)
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
namespace GlobalTheory.CompanionTheory.ModelS
end GlobalTheory.CompanionTheory.ModelS


