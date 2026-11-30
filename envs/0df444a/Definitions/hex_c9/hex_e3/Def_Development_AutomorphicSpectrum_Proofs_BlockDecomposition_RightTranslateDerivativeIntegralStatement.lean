-- Prove2me | Definitions.hex_c9.hex_e3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RightTranslateDerivativeIntegralStatement
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RightTranslateDerivativeIntegralStatement
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-28T13:32:27.411081+00:00
-- url     : https://prove2.me/theorems/c9e39e86-bde3-44a6-8726-0dce9b459ced
-- title:
--   Right Translate Derivative Integral Statement
-- statement:
--   Definitions and structural lemmas for Right Translate Derivative Integral Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RightTranslateDerivativeIntegralStatement.lean

import Mathlib
import Definitions.hex_c4.hex_01.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RightTranslateDerivativeIntegral
import Definitions.hex_41.hex_cf.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RwAppend
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Finset Filter Topology
open scoped ContDiff ComplexConjugate InnerProductSpace ZeroAtInfty
open PositivityTheory.RgTw (Mat G)
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Fc GlobalTheory.CompanionTheory.PresSobA
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
noncomputable section


