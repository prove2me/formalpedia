-- Prove2me | Definitions.hex_f1.hex_b2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegralRrEqZero
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegralRrEqZero
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T13:24:04.675082+00:00
-- url     : https://prove2.me/theorems/f1b21b21-0d84-585b-a832-190fdbe0b844
-- title:
--   Integral Rr Eq Zero
-- statement:
--   Definitions and structural lemmas for Integral Rr Eq Zero, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IntegralRrEqZero.lean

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
namespace GlobalTheory.CompanionTheory.WaveSpd
end GlobalTheory.CompanionTheory.WaveSpd


