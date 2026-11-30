-- Prove2me | solution 1 for GlobalTheory.FrameModel.mem_eigPart_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T01:06:40.918155+00:00
-- url     : https://prove2.me/submissions/845bfcb2-c005-4ea1-94c4-c5b19130f2ae

import Mathlib
import Definitions.hex_44.hex_db.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsBasisOfBot
import Definitions.hex_54.hex_27.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_QuotientEigenDifference
import Definitions.hex_a2.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemSpanValuationSubringIff
import Theorems.hex_6e.hex_54.Thm_GlobalTheory_FrameModel_mem_iSup_eig_iff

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
theorem _root_.solution (hv : v.Integers O) {Λ : Type} [CommRing Λ] [Finite (Λ →+* O)] {h N : ℕ}
    (ρ : Λ → Matrix (Fin h) (Fin h) O) (Φ : (Fin h → C) ≃ₗ[C] ((Λ →+* O) → Fin N → C))
    (hΦ : ∀ l z σ, Φ ((ρ l).map (algebraMap O C) *ᵥ z) σ = algebraMap O C (σ l) • Φ z σ)
    (τ : Λ →+* O) (L : Submodule O (Fin h → O)) (x : Fin h → C) :
    x ∈ eigPart C ρ τ L ↔ x ∈ eig C ρ τ ∧ ∃ t ∈ L, Φ (incl C h t) τ = Φ x τ := by
  unfold eigPart
  rw [Submodule.mem_inf, Submodule.restrictScalars_mem, Submodule.mem_sup]
  refine and_congr Iff.rfl ⟨?_, ?_⟩
  · rintro ⟨_, ⟨t, ht, rfl⟩, r, hr, rfl⟩
    rw [Submodule.restrictScalars_mem, mem_iSup_eig_iff v hv ρ Φ hΦ] at hr
    exact ⟨t, ht, by rw [map_add, Pi.add_apply, hr, add_zero]⟩
  · rintro ⟨t, ht, e⟩
    refine ⟨_, ⟨t, ht, rfl⟩, x - incl C h t, ?_, by abel⟩
    rw [Submodule.restrictScalars_mem, mem_iSup_eig_iff v hv ρ Φ hΦ, map_sub, Pi.sub_apply, e,
      sub_self]
end GlobalTheory.FrameModel
