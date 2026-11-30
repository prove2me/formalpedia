-- Prove2me | solution 1 for LevelTowerAlt.cm_bij
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T10:35:41.124931+00:00
-- url     : https://prove2.me/submissions/0afb2bfc-8a98-46bd-a807-974ef2f34f37

import Mathlib
import Definitions.hex_e5.hex_09.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsEigFrames
import Definitions.hex_f5.hex_6f.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_EmbEquivSymmApply
import Definitions.hex_5c.hex_98.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_FiniteOfTorsion
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
open NumberField Matrix GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped ComplexConjugate ComplexOrder
noncomputable section
namespace LevelTowerAlt
section Index
variable {E : Type} [Field E] [NumberField E] {M N : Type} [AddCommGroup M] [Module (𝓞 E) M] [AddCommGroup N]
  [Module (𝓞 E) N]
end Index
section Riem
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {g : ℕ} {Λ : Type} [AddCommGroup Λ] [Module (𝓞 E) Λ]
  {Ψ : Type} [Fintype Ψ] (R : RiemLat E g Λ)
private theorem starRingEnd_comp_starRingEnd_comp {A : Type} [Ring A] (f : A →+* ℂ) :
    (starRingEnd ℂ).comp ((starRingEnd ℂ).comp f) = f := by
  ext x
  simp
end Riem
end LevelTowerAlt
end
end

set_option autoImplicit false
open NumberField Matrix GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped ComplexConjugate ComplexOrder
noncomputable section
open LevelTowerAlt
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {g : ℕ} {Λ : Type} [AddCommGroup Λ] [Module (𝓞 E) Λ]
  {Ψ : Type} [Fintype Ψ] (R : RiemLat E g Λ)
omit [Fintype Ψ]
namespace LevelTowerAlt
theorem _root_.solution {σ : Ψ → (𝓞 E →+* ℂ)} (hσ : IsCMFam σ) :
    Function.Bijective (Sum.elim σ fun τ => (starRingEnd ℂ).comp (σ τ)) := by
  obtain ⟨hinj, hiff⟩ := hσ
  constructor
  · rintro (a | a) (b | b) h
    · simp only [Sum.elim_inl] at h
      rw [hinj h]
    · simp only [Sum.elim_inl, Sum.elim_inr] at h
      exact absurd ⟨a, h⟩ ((hiff (σ b)).1 ⟨b, rfl⟩)
    · simp only [Sum.elim_inl, Sum.elim_inr] at h
      exact absurd ⟨b, h.symm⟩ ((hiff (σ a)).1 ⟨a, rfl⟩)
    · simp only [Sum.elim_inr] at h
      have h' := congrArg (fun f => (starRingEnd ℂ).comp f) h
      simp only [starRingEnd_comp_starRingEnd_comp] at h'
      rw [hinj h']
  · intro s
    by_cases hs : ∃ τ, σ τ = s
    · obtain ⟨τ, hτ⟩ := hs
      exact ⟨Sum.inl τ, hτ⟩
    · have h2 : ∃ τ, σ τ = (starRingEnd ℂ).comp s := by
        by_contra hn
        exact hs ((hiff s).2 hn)
      obtain ⟨τ, hτ⟩ := h2
      refine ⟨Sum.inr τ, ?_⟩
      simp only [Sum.elim_inr, hτ, starRingEnd_comp_starRingEnd_comp]
end LevelTowerAlt
