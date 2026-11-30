-- Prove2me | Definitions.hex_c0.hex_f6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WaveUniqueness
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WaveUniqueness
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T12:26:38.113051+00:00
-- url     : https://prove2.me/theorems/c0f6baf3-e65c-4bbb-ac14-ad2e84d32502
-- title:
--   Wave Uniqueness
-- statement:
--   Definitions and structural lemmas for Wave Uniqueness, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WaveUniqueness.lean

import Mathlib
import Definitions.hex_8c.hex_cc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FactorRapid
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
namespace GlobalTheory.CompanionTheory.KerFc
open PositivityTheory.RgTw (Mat G)
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Fc
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
namespace Uniq
variable {n : ℕ}
section Rd
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
end Rd
end Uniq
end GlobalTheory.CompanionTheory.KerFc


