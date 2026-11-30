-- Prove2me | Definitions.hex_fe.hex_98.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WaveTimeReversal
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WaveTimeReversal
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T11:54:51.822833+00:00
-- url     : https://prove2.me/theorems/fe985cff-471a-5934-a481-2728e9154f93
-- title:
--   Wave Time Reversal
-- statement:
--   Definitions and structural lemmas for Wave Time Reversal, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WaveTimeReversal.lean

import Definitions.hex_bd.hex_b7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Rr
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Finset
open scoped ContDiff ComplexConjugate InnerProductSpace
open PositivityTheory.RgBcC GlobalTheory.CompanionTheory.WaveSpd
open PositivityTheory.RgTw (Mat G)
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
namespace GlobalTheory.CompanionTheory.WaveSpd
end GlobalTheory.CompanionTheory.WaveSpd


