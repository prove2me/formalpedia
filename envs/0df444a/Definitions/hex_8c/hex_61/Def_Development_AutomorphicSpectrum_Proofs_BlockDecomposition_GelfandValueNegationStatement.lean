-- Prove2me | Definitions.hex_8c.hex_61.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GelfandValueNegationStatement
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GelfandValueNegationStatement
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-28T12:41:09.832062+00:00
-- url     : https://prove2.me/theorems/8c613c11-d7e5-50b9-b8d0-6a485358a6b6
-- title:
--   Gelfand Value Negation Statement
-- statement:
--   Definitions and structural lemmas for Gelfand Value Negation Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/GelfandValueNegationStatement.lean

import Mathlib
import Definitions.hex_4f.hex_1a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GelfandValueNegation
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


