-- Prove2me | Definitions.hex_ae.hex_77.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SkewHermitianUnitaryFlow
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SkewHermitianUnitaryFlow
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T12:05:07.352049+00:00
-- url     : https://prove2.me/theorems/ae774d8d-78d0-532c-8060-54dfd1bd0865
-- title:
--   Skew Hermitian Unitary Flow
-- statement:
--   Definitions and structural lemmas for Skew Hermitian Unitary Flow, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SkewHermitianUnitaryFlow.lean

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
namespace GlobalTheory.CompanionTheory.WaveSpd.UnitaryCurve
section RingNorm
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
end RingNorm
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
end GlobalTheory.CompanionTheory.WaveSpd.UnitaryCurve


