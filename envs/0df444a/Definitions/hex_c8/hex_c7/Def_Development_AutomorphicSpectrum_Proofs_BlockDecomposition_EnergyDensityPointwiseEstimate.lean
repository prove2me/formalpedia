-- Prove2me | Definitions.hex_c8.hex_c7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EnergyDensityPointwiseEstimate
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EnergyDensityPointwiseEstimate
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T14:22:25.798204+00:00
-- url     : https://prove2.me/theorems/c8c76d57-3717-4265-bc17-fc14c84041de
-- title:
--   Energy Density Pointwise Estimate
-- statement:
--   Definitions and structural lemmas for Energy Density Pointwise Estimate, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/EnergyDensityPointwiseEstimate.lean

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
namespace GlobalTheory.CompanionTheory.WaveSpd
end GlobalTheory.CompanionTheory.WaveSpd


