-- Prove2me | solution 1 for GlobalTheory.HeckeFamilyMatrices.CocBound.exists_extend_cocyc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T16:22:10.198133+00:00
-- url     : https://prove2.me/submissions/1492e64c-9267-4523-89a5-3e2bc638d9ca

import Mathlib
import Definitions.hex_cf.hex_04.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MemTwInv
import Definitions.hex_a3.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FinrankCocyclesAddTwistedInvariantLeExtension

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.HeckeFamilyMatrices GlobalTheory.HeckeFamilyMatrices.CocBound
variable {G : Type} [Group G] {E : Type} [AddCommGroup E] [Module ℂ E]
namespace GlobalTheory.HeckeFamilyMatrices.CocBound
theorem _root_.solution (Γ : Subgroup G) (ρ : G → E →ₗ[ℂ] E)
    (hmul : ∀ g h v, ρ (g * h) v = ρ h (ρ g v)) (z : Γ → E) (hz : z ∈ cocyc Γ ρ) :
    ∃ u : G → E, ∀ (γ : Γ) (x : G), u (γ * x) = ρ x (z γ) + u x := by
  classical
  let r : G → G := fun x => (Quotient.mk (QuotientGroup.rightRel Γ) x).out
  have hr : ∀ x, x * (r x)⁻¹ ∈ Γ := fun x =>
    QuotientGroup.rightRel_apply.1 (Quotient.exact (Quotient.out_eq
      (Quotient.mk (QuotientGroup.rightRel Γ) x)))
  have hrγ : ∀ (γ : Γ) (x : G), r (γ * x) = r x := fun γ x => by
    have : Quotient.mk (QuotientGroup.rightRel Γ) ((γ : G) * x)
        = Quotient.mk (QuotientGroup.rightRel Γ) x := by
      apply Eq.symm
      apply Quotient.sound
      apply QuotientGroup.rightRel_apply.2
      simp
    simp only [r, this]
  refine ⟨fun x => ρ (r x) (z ⟨x * (r x)⁻¹, hr x⟩), fun γ x => ?_⟩
  have h1 : (⟨(γ : G) * x * (r (γ * x))⁻¹, hr _⟩ : Γ) = γ * ⟨x * (r x)⁻¹, hr x⟩ := by
    apply Subtype.ext
    simp [hrγ, mul_assoc]
  show ρ (r (γ * x)) (z ⟨(γ : G) * x * (r (γ * x))⁻¹, hr _⟩) = _
  rw [h1, hz, hrγ, map_add, ← hmul]
  simp
end GlobalTheory.HeckeFamilyMatrices.CocBound
