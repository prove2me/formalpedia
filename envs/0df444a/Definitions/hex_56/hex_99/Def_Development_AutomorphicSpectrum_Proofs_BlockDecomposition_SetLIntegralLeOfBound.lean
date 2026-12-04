-- Prove2me | Definitions.hex_56.hex_99.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SetLIntegralLeOfBound
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SetLIntegralLeOfBound
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-03T14:03:30.646094+00:00
-- url     : https://prove2.me/theorems/5699686a-e9fe-5258-9569-109c603fdde3
-- title:
--   Set LIntegral Le Of Bound
-- statement:
--   Definitions and structural lemmas for Set LIntegral Le Of Bound, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SetLIntegralLeOfBound.lean

import Mathlib
import Definitions.hex_9e.hex_c7.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_ExponentialNegativity_L2DecayOfCountEscape
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology
open GroundTheory.Global GroundTheory.Automorphic GroundTheory.Automorphic.Reduction GroundTheory.Automorphic.AutomorphicForm
open scoped ENNReal
namespace GlobalTheory.CompanionTheory.SlabGlue
open PositivityTheory.Rg.Rs.An
def part (n : ℕ) (c : Fin (n - 1) → ℝ) : Fin n → ℝ :=
  fun i => ∑ j : Fin (n - 1), if (i : ℕ) ≤ j then c j else 0
end GlobalTheory.CompanionTheory.SlabGlue
end


