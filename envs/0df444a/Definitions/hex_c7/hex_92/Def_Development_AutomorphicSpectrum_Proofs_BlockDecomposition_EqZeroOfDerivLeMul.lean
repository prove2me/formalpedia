-- Prove2me | Definitions.hex_c7.hex_92.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EqZeroOfDerivLeMul
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EqZeroOfDerivLeMul
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-28T12:03:03.377673+00:00
-- url     : https://prove2.me/theorems/c792964a-7abc-57b6-af64-13bd53bf7d31
-- title:
--   Eq Zero Of Deriv Le Mul
-- statement:
--   Definitions and structural lemmas for Eq Zero Of Deriv Le Mul, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/EqZeroOfDerivLeMul.lean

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
namespace GlobalTheory.CompanionTheory.WaveSpd.GronwallZero
end GlobalTheory.CompanionTheory.WaveSpd.GronwallZero


