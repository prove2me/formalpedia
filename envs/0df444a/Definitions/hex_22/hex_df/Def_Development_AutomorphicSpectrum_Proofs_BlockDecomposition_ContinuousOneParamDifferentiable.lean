-- Prove2me | Definitions.hex_22.hex_df.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousOneParamDifferentiable
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousOneParamDifferentiable
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T14:18:04.65271+00:00
-- url     : https://prove2.me/theorems/22df06d8-b63f-5c08-9efa-b3092f306204
-- title:
--   Continuous One Param Differentiable
-- statement:
--   Definitions and structural lemmas for Continuous One Param Differentiable, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ContinuousOneParamDifferentiable.lean

import Mathlib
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
namespace GlobalTheory.CompanionTheory.OneParam
end GlobalTheory.CompanionTheory.OneParam


