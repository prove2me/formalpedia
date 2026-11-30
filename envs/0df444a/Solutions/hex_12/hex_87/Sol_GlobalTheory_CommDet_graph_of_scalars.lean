-- Prove2me | solution 1 for GlobalTheory.CommDet.graph_of_scalars
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T12:55:08.106699+00:00
-- url     : https://prove2.me/submissions/b2027bd1-0060-48ef-ad12-96af832f0de6

import Mathlib
import Definitions.hex_f6.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsStableGraphOfEqualAnnihilators

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module
open GlobalTheory GlobalTheory.CommDet
variable {V : Type} [AddCommGroup V] [Module ℂ V] {ι : Type}
namespace GlobalTheory.CommDet
theorem _root_.solution (C : ι → Subalgebra ℂ (Module.End ℂ V)) (U₁ U₂ : Submodule ℂ V)
    (h₁ : U₁ ≠ ⊥) (h₂ : U₂ ≠ ⊥)
    (hs : ∀ v, ∀ a ∈ C v, ∃ μ : ℂ, (∀ x ∈ U₁, a x = μ • x) ∧ (∀ x ∈ U₂, a x = μ • x)) :
    ∃ X, Graph C U₁ U₂ X := by
  obtain ⟨x₁, hx₁, hx₁0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h₁
  obtain ⟨x₂, hx₂, hx₂0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h₂
  refine ⟨ℂ ∙ (x₁, x₂), ?_, ?_, ?_, ?_, ?_⟩
  · rw [Ne, Submodule.span_singleton_eq_bot]
    intro h
    exact hx₁0 (congrArg Prod.fst h)
  · intro z hz
    obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.mp hz
    exact ⟨U₁.smul_mem t hx₁, U₂.smul_mem t hx₂⟩
  · intro v c hc z hz
    obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.mp hz
    obtain ⟨μ, hμ₁, hμ₂⟩ := hs v c hc
    rw [Submodule.mem_span_singleton]
    refine ⟨t * μ, ?_⟩
    ext
    · simp [hμ₁ x₁ hx₁, smul_smul]
    · simp [hμ₂ x₂ hx₂, smul_smul]
  · intro u hu
    obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp hu
    have e1 : t • x₁ = 0 := congrArg Prod.fst ht
    have e2 : t • x₂ = u := congrArg Prod.snd ht
    have : t = 0 := (smul_eq_zero.mp e1).resolve_right hx₁0
    rw [← e2, this, zero_smul]
  · intro u hu
    obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp hu
    have e1 : t • x₁ = u := congrArg Prod.fst ht
    have e2 : t • x₂ = 0 := congrArg Prod.snd ht
    have : t = 0 := (smul_eq_zero.mp e2).resolve_right hx₂0
    rw [← e1, this, zero_smul]
end GlobalTheory.CommDet
