-- Prove2me | Definitions.hex_84.hex_f4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LeftConvolutionApproximationStatement
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LeftConvolutionApproximationStatement
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T14:42:08.24442+00:00
-- url     : https://prove2.me/theorems/84f47efe-051e-56ac-a671-b91b5e4139a6
-- title:
--   Left Convolution Approximation Statement
-- statement:
--   Definitions and structural lemmas for Left Convolution Approximation Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LeftConvolutionApproximationStatement.lean

import Mathlib
import Definitions.hex_d4.hex_97.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LeftConvolutionApproximation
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


