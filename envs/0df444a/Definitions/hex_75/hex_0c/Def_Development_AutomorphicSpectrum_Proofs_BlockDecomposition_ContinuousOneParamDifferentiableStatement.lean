-- Prove2me | Definitions.hex_75.hex_0c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousOneParamDifferentiableStatement
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousOneParamDifferentiableStatement
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-28T14:32:40.069159+00:00
-- url     : https://prove2.me/theorems/750ccd90-0dce-5d83-8b78-1f642a2eda74
-- title:
--   Continuous One Param Differentiable Statement
-- statement:
--   Definitions and structural lemmas for Continuous One Param Differentiable Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ContinuousOneParamDifferentiableStatement.lean

import Mathlib
import Definitions.hex_22.hex_df.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousOneParamDifferentiable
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


