-- Prove2me | Definitions.hex_78.hex_b3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LengthFunctionFactsHold
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LengthFunctionFactsHold
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T11:48:16.306913+00:00
-- url     : https://prove2.me/theorems/78b3e875-d19a-5423-a904-9a9aa68cc946
-- title:
--   Length Function Facts Hold
-- statement:
--   Definitions and structural lemmas for Length Function Facts Hold, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LengthFunctionFactsHold.lean

import Mathlib
import Definitions.hex_10.hex_68.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_WaveSt
import Definitions.hex_d0.hex_1a.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_RightHolRightHolEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Finset
open scoped ContDiff ComplexConjugate Topology
namespace GlobalTheory.CompanionTheory.LengthGL
open PositivityTheory.RgTw (Mat G)
open PositivityTheory.RgBcC
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {n : ℕ}
def hs (y : Mat n) : ℝ := ∑ a, ∑ b, ‖y a b‖ ^ 2
def ent (a b : Fin n) : Mat n →L[ℝ] ℂ := LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℝ ℂ a b)
end GlobalTheory.CompanionTheory.LengthGL


