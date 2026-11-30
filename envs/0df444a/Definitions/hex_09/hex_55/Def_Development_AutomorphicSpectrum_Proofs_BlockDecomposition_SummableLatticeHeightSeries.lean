-- Prove2me | Definitions.hex_09.hex_55.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SummableLatticeHeightSeries
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SummableLatticeHeightSeries
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-27T11:46:02.453875+00:00
-- url     : https://prove2.me/theorems/0955b691-acd5-56c0-b031-d003c8e258d3
-- title:
--   Summable Lattice Height Series
-- statement:
--   Definitions and structural lemmas for Summable Lattice Height Series, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SummableLatticeHeightSeries.lean

import Mathlib
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField NumberField.InfinitePlace NumberField.mixedEmbedding Filter Topology
open scoped Classical
namespace GlobalTheory.CompanionTheory.KMajSum
variable {K : Type} [Field K] [NumberField K]
noncomputable def bump (w : InfinitePlace K) (M : ℕ) (x : K) : ℝ :=
  if ∃ a : 𝓞 K, (a : K) = (M : K) * x then ((1 + w x) ^ (5 / 2 : ℝ))⁻¹ else 0
end GlobalTheory.CompanionTheory.KMajSum


