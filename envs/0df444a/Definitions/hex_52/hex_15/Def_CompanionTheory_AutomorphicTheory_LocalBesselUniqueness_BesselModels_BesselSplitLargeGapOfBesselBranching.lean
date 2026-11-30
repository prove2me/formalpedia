-- Prove2me | Definitions.hex_52.hex_15.Def_CompanionTheory_AutomorphicTheory_LocalBesselUniqueness_BesselModels_BesselSplitLargeGapOfBesselBranching
-- name    : CompanionTheory_AutomorphicTheory_LocalBesselUniqueness_BesselModels_BesselSplitLargeGapOfBesselBranching
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T15:32:24.366442+00:00
-- url     : https://prove2.me/theorems/5215f5b8-a7d6-58ef-82d4-3fe93c7db824
-- title:
--   Bessel Split Large Gap Of Bessel Branching
-- statement:
--   Definitions and structural lemmas for Bessel Split Large Gap Of Bessel Branching, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/LocalBesselUniqueness/BesselModels/BesselSplitLargeGapOfBesselBranching.lean

import Definitions.hex_52.hex_1e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CasimirReductionTheory_BesselSplit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace CompanionTheory.Lime.BM
open Formalism.L2.SG.BesselSplit
open Formalism.MainNotions.S Formalism.MainNotions.CayleySignature MeasureTheory Finset
open scoped InnerProductSpace
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
def BesselSplitLargeGap : Prop :=
  ∀ (k r : ℕ) (ε : Fin (2 * r + k + 1) → Bool) (lam : Fin (2 * r + k + 1) → ℝ) (h : ℝ)
    (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (σ : Mat k r → (H →L[ℂ] H))
    (z : Fin (2 * r + k + 1) → ℂ) (c : Fin r → ℂ) (u : Fin k → ℝ)
    (Vp : Type) [NormedAddCommGroup Vp] [InnerProductSpace ℂ Vp] [FiniteDimensional ℂ Vp]
    (π : Mat k r → (Vp →L[ℂ] Vp)) (μW μN : Measure (Formalism.QuantumDeterminants.Mt k r)),
    1 ≤ k → Formalism.QuantumDeterminants.GapAtLeast ε lam h → 120 * ((2 * r + k + 1 : ℕ) : ℝ) ^ 3 ≤ h →
    Formalism.QuantumDeterminants.IsHCParam lam → IsDSHpk k r ε lam σ → Formalism.QuantumDeterminants.inWb k r z → 0 < Formalism.QuantumDeterminants.Tz k r z →
    (∀ a, c a ≠ 0) → IsHCTypeW k r z u π →
    IsHaarOn (Formalism.QuantumDeterminants.UWset k r z) μW → IsHaarOn (Formalism.QuantumDeterminants.Nset k r) μN →
    (∃ B : H → Vp, IsBesselMapSm (k := k) (r := r) z (psiGen k r z c) σ π B ∧
      ∃ x ∈ smoothVecs (k := k) (r := r) σ, B x ≠ 0) →
    ∃ v ∈ smoothVecs (k := k) (r := r) σ, ∃ v' ∈ smoothVecs (k := k) (r := r) σ,
      beOp μW μN σ π (psiGen k r z c) v v' ≠ 0
end CompanionTheory.Lime.BM


