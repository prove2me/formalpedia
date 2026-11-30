-- Prove2me | Definitions.hex_ff.hex_a3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WaveKernelConvolutionStatement
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WaveKernelConvolutionStatement
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-28T14:33:12.675797+00:00
-- url     : https://prove2.me/theorems/ffa39915-bb83-59c3-b8c7-e16255d6d985
-- title:
--   Wave Kernel Convolution Statement
-- statement:
--   Definitions and structural lemmas for Wave Kernel Convolution Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WaveKernelConvolutionStatement.lean

import Mathlib
import Definitions.hex_e3.hex_f2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WaveKernelConvolution
import Definitions.hex_10.hex_68.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_WaveSt
import Definitions.hex_4a.hex_f6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsMultOfFintype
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
open PositivityTheory.RgTw (Mat G)
open PositivityTheory.RgBcC
open GlobalTheory.CompanionTheory.WaveMult
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace


