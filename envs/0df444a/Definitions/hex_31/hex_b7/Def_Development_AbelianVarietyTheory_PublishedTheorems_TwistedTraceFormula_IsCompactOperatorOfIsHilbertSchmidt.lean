-- Prove2me | Definitions.hex_31.hex_b7.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_IsCompactOperatorOfIsHilbertSchmidt
-- name    : Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_IsCompactOperatorOfIsHilbertSchmidt
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-04T09:15:46.124715+00:00
-- url     : https://prove2.me/theorems/31b70cb9-76a7-5807-b134-d8a6e46eb6f8
-- title:
--   Is Compact Operator Of Is Hilbert Schmidt
-- statement:
--   Definitions and structural lemmas for Is Compact Operator Of Is Hilbert Schmidt, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/TwistedTraceFormula/IsCompactOperatorOfIsHilbertSchmidt.lean

import Mathlib
import Definitions.hex_4a.hex_3f.Def_Development_AbelianVarietyTheory_Definitions_Foundations_InnerEqZeroOfNotUEquiv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.OpTrace GlobalTheory.AutMult Filter ContinuousLinearMap Module.End
open scoped InnerProductSpace Topology
namespace GlobalTheory.DiscreteSum
section Compact
variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
end Compact
variable {G K H : Type} [Group G] [TopologicalSpace G] [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]
def IsDiscreteSum (ρ : G →* (K →L[ℂ] K)) : Prop :=
  (∃ (ι : Type) (W : ι → Submodule ℂ K), (∀ i, IsIrredSubrep ρ (W i)) ∧
    IsHilbertSum ℂ (fun i => W i) fun i => (W i).subtypeₗᵢ) ∧
  ∀ R : IrrU G, multIn R.π ρ ⊤ < Cardinal.aleph0
variable {ρ : G →* (K →L[ℂ] K)} {π : G →* (H →L[ℂ] H)} {W : Submodule ℂ K}
def EnoughCompact (ρ : G →* (K →L[ℂ] K)) : Prop :=
  ∀ v : K, v ≠ 0 → ∃ A : K →L[ℂ] K, IsCompactOperator A ∧ (∀ S ∈ homIn ρ ρ ⊤, ∀ x, A (S x) = S (A x)) ∧ A v ≠ 0
end GlobalTheory.DiscreteSum
end


