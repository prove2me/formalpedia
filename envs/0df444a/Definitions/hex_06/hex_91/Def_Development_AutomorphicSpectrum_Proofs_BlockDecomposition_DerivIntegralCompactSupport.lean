-- Prove2me | Definitions.hex_06.hex_91.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DerivIntegralCompactSupport
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DerivIntegralCompactSupport
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T12:00:26.120086+00:00
-- url     : https://prove2.me/theorems/0691b2f4-1ad2-49d5-963b-96b64a7dec86
-- title:
--   Deriv Integral Compact Support
-- statement:
--   Definitions and structural lemmas for Deriv Integral Compact Support, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DerivIntegralCompactSupport.lean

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
open scoped ContDiff ComplexConjugate InnerProductSpace Topology
open PositivityTheory.RgBcC GlobalTheory.CompanionTheory.WaveSpd
open PositivityTheory.RgTw (Mat G)
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
namespace GlobalTheory.CompanionTheory.WaveSpd.IntDeriv
variable {n : ℕ}
end GlobalTheory.CompanionTheory.WaveSpd.IntDeriv


