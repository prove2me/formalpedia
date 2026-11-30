-- Prove2me | Definitions.hex_2b.hex_3e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TranslatedLengthBoundedDerivativeStatement
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TranslatedLengthBoundedDerivativeStatement
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T13:05:54.177593+00:00
-- url     : https://prove2.me/theorems/2b3ea34c-33e4-5e65-8736-909cab110598
-- title:
--   Translated Length Bounded Derivative Statement
-- statement:
--   Definitions and structural lemmas for Translated Length Bounded Derivative Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TranslatedLengthBoundedDerivativeStatement.lean

import Mathlib
import Definitions.hex_84.hex_25.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TranslatedLengthBoundedDerivative
import Definitions.hex_bd.hex_b7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Rr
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
open PositivityTheory.RgBcC GlobalTheory.CompanionTheory.WaveSpd
open PositivityTheory.RgTw (Mat G)
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace


