-- Prove2me | Definitions.hex_9d.hex_fb.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MollificationAeEqConvolutionStatement
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MollificationAeEqConvolutionStatement
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T14:43:53.264532+00:00
-- url     : https://prove2.me/theorems/9dfb9dff-568b-4057-9431-0b4cd42e7ee1
-- title:
--   Mollification Ae Eq Convolution Statement
-- statement:
--   Definitions and structural lemmas for Mollification Ae Eq Convolution Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MollificationAeEqConvolutionStatement.lean

import Mathlib
import Definitions.hex_72.hex_32.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MollificationAeEqConvolution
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


