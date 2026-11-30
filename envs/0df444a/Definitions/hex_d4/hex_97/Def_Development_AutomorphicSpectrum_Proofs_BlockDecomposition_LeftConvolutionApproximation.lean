-- Prove2me | Definitions.hex_d4.hex_97.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LeftConvolutionApproximation
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LeftConvolutionApproximation
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T14:29:34.653049+00:00
-- url     : https://prove2.me/theorems/d497ffaf-137d-5c8d-a1fe-ce2e70f01dfc
-- title:
--   Left Convolution Approximation
-- statement:
--   Definitions and structural lemmas for Left Convolution Approximation, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LeftConvolutionApproximation.lean

import Mathlib
import Definitions.hex_41.hex_cf.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RwAppend
import Definitions.hex_b1.hex_1a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RegularRepresentationContinuous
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
namespace GlobalTheory.CompanionTheory.PresSobA
end GlobalTheory.CompanionTheory.PresSobA


