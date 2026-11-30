-- Prove2me | Definitions.hex_8b.hex_c4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WaveKernelCompositionStatement
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WaveKernelCompositionStatement
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T13:39:40.681053+00:00
-- url     : https://prove2.me/theorems/8bc466ab-885c-59dd-9f1e-9ae5f865e822
-- title:
--   Wave Kernel Composition Statement
-- statement:
--   Definitions and structural lemmas for Wave Kernel Composition Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WaveKernelCompositionStatement.lean

import Mathlib
import Definitions.hex_b3.hex_67.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WaveKernelComposition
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


