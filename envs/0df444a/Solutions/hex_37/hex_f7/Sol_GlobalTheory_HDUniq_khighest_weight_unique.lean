-- Prove2me | solution 1 for GlobalTheory.HDUniq.khighest_weight_unique
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T15:18:28.998013+00:00
-- url     : https://prove2.me/submissions/03bceb34-7528-47d5-9133-ba62161a2a44

import Mathlib
import Definitions.hex_f7.hex_db.Def_CompanionTheory_HarishChandraModules_LowKTypeMultiplicity_EigenspaceCyclicDensity_LowKMultOneP
import Definitions.hex_04.hex_af.Def_CompanionTheory_HarishChandraModules_LowKTypeMultiplicity_DiscreteSeriesCharacters_DiscreteSeriesInfinitesimalCharacter
import Definitions.hex_59.hex_09.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HolomorphicDiscreteSeries
import Definitions.hex_4d.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompactHighestWeightUniqueOfIrreducible
import Theorems.hex_b7.hex_15.Thm_CompanionTheory_D_DSIC_hLowSpan
import Theorems.hex_49.hex_5e.Thm_GlobalTheory_HDUniq_cdom_antisymm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.HolDS
open Formalism.REAL (GlRel IsUnitary IsWeight KHighest root Jm inG)
open Formalism.QuantumDeterminants (lowK IsHCParam)
open Formalism.MainNotions.S (IsURepOn IsIrredOn UJset IsKFin IsKTypeOf IsKStableOn IsDS lowKSub vNormSq)
open CompanionTheory.D.DSIC (KRel KUnit KStab IsSmMod)
open CompanionTheory.D.LK (IsKMod IsMin)
open scoped InnerProductSpace
open GlobalTheory GlobalTheory.HDUniq
theorem solution : ∀ (n : ℕ) (ε : Fin n → Bool) (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (E : Fin n → Fin n → Module.End ℂ V), KRel ε E → KUnit ε E → ∀ L : Submodule ℂ V, FiniteDimensional ℂ L →
    KStab ε E L → (∀ L' ≤ L, KStab ε E L' → L' = ⊥ ∨ L' = L) → ∀ (Λ : Fin n → ℝ) (v : V), v ∈ L → v ≠ 0 →
    KHighest ε E Λ v → (∀ ν : Fin n → ℝ, ∀ x ∈ L, x ≠ 0 → KHighest ε E ν x → ν = Λ) := by
  intro n ε V _ _ E hR hU L hfin hst hirr Λ v hvL hv0 hv ν x hxL hx0 hx
  have dom : ∀ (μ : Fin n → ℝ) (y : V) (μ' : Fin n → ℝ) (z : V), y ∈ L → y ≠ 0 → KHighest ε E μ y →
      z ∈ L → z ≠ 0 → IsWeight E μ' z → PI.UpqRep.CDom ε μ' μ := by
    intro μ y μ' z hyL hy0 hy hzL hz0 hz
    obtain ⟨L₁, hle, hyL₁, hst₁, -, hdom, -⟩ :=
      CompanionTheory.D.DSIC.hLowSpan n ε V E μ y L hR hU hy0 hy hfin hst hyL
    have hL₁ : L₁ = L := by
      rcases hirr L₁ hle hst₁ with h | h
      · exact absurd (by simpa [h] using hyL₁) hy0
      · exact h
    exact hdom μ' z (hL₁ ▸ hzL) hz0 hz
  exact cdom_antisymm (dom Λ v ν x hvL hv0 hv hxL hx0 hx.1) (dom ν x Λ v hxL hx0 hx hvL hv0 hv.1)
