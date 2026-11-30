-- Prove2me | Definitions.hex_cb.hex_0a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WaveRepresentation
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WaveRepresentation
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T13:29:42.855907+00:00
-- url     : https://prove2.me/theorems/cb0a7d8f-33e2-5e5f-81a4-626e5553162e
-- title:
--   Wave Representation
-- statement:
--   Definitions and structural lemmas for Wave Representation, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WaveRepresentation.lean

import Mathlib
import Definitions.hex_8c.hex_cc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FactorRapid
import Definitions.hex_d5.hex_e9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FunctionalCalculusFirstAssumption
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Finset Filter Topology
open scoped ContDiff ComplexConjugate InnerProductSpace ZeroAtInfty
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Fc
open PositivityTheory.RgTw (Mat G)
open GlobalTheory.CompanionTheory.WaveFc.Asm
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
namespace GlobalTheory.CompanionTheory.KerFc
variable {n : ℕ}
section Main
variable [MeasurableSpace (G n)] [BorelSpace (G n)] {μ : Measure (G n)} [μ.IsHaarMeasure]
end Main
end GlobalTheory.CompanionTheory.KerFc


