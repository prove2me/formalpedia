-- Prove2me | Definitions.hex_d2.hex_59.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RightDerivativeLowerBlockAtOneStatement
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RightDerivativeLowerBlockAtOneStatement
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-04T13:22:57.546073+00:00
-- url     : https://prove2.me/theorems/d2591b87-7a27-5c86-b34e-826cea777ed2
-- title:
--   Right Derivative Lower Block At One Statement
-- statement:
--   Definitions and structural lemmas for Right Derivative Lower Block At One Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RightDerivativeLowerBlockAtOneStatement.lean

import Mathlib
import Definitions.hex_3b.hex_9d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RightDerivativeLowerBlockAtOne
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


