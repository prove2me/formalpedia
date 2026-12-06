-- Prove2me | Definitions.hex_09.hex_a1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InducedFunctionKHighestWeightStatement
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InducedFunctionKHighestWeightStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T03:03:18.114231+00:00
-- url     : https://prove2.me/theorems/09a1026e-24a6-5ef3-adb4-ded3eb759ca8
-- title:
--   Induced Function KHighest Weight Statement
-- statement:
--   Definitions and structural lemmas for Induced Function KHighest Weight Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/InducedFunctionKHighestWeightStatement.lean

import Mathlib
import Definitions.hex_02.hex_b5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InducedFunctionKHighestWeight
import Mathlib
import Definitions.hex_12.hex_74.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OrderedCechToCatCochainsOneApplyValueAtSubset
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


