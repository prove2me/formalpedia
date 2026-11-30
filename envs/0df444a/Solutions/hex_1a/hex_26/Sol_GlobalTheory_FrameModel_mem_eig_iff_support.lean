-- Prove2me | solution 1 for GlobalTheory.FrameModel.mem_eig_iff_support
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T10:54:48.471828+00:00
-- url     : https://prove2.me/submissions/3f128876-47b7-4601-8db1-0c5df26844b7

import Mathlib
import Definitions.hex_44.hex_db.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsBasisOfBot
import Definitions.hex_54.hex_27.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_QuotientEigenDifference
import Definitions.hex_a2.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemSpanValuationSubringIff
import Theorems.hex_0b.hex_ee.Thm_GlobalTheory_FrameModel_mem_eig_iff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.SandwichMaps GlobalTheory.DetInv Matrix
open GlobalTheory GlobalTheory.FrameModel
variable {C : Type} [Field C] (v : Valuation C NNReal) {O : Type} [CommRing O] [Algebra O C]
namespace GlobalTheory.FrameModel
theorem _root_.solution (hv : v.Integers O) {Λ : Type} [CommRing Λ] {h N : ℕ}
    (ρ : Λ → Matrix (Fin h) (Fin h) O) (Φ : (Fin h → C) ≃ₗ[C] ((Λ →+* O) → Fin N → C))
    (hΦ : ∀ l z σ, Φ ((ρ l).map (algebraMap O C) *ᵥ z) σ = algebraMap O C (σ l) • Φ z σ)
    (τ : Λ →+* O) (x : Fin h → C) : x ∈ eig C ρ τ ↔ ∀ σ, σ ≠ τ → Φ x σ = 0 := by
  rw [mem_eig_iff]
  constructor
  · intro hx σ hσ
    obtain ⟨l, hl⟩ : ∃ l, σ l ≠ τ l := by
      by_contra hc
      push Not at hc
      exact hσ (RingHom.ext hc)
    have e := hΦ l x σ
    rw [hx l, map_smul, Pi.smul_apply, ← sub_eq_zero, ← sub_smul, smul_eq_zero] at e
    rcases e with e | e
    · exact absurd (hv.hom_inj (sub_eq_zero.1 e)).symm hl
    · exact e
  · intro hx l
    apply Φ.injective
    funext σ
    rw [hΦ, map_smul, Pi.smul_apply]
    by_cases hσ : σ = τ
    · rw [hσ]
    · rw [hx σ hσ, smul_zero, smul_zero]
end GlobalTheory.FrameModel
