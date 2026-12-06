-- Prove2me | solution 1 for GlobalTheory.TwBridge.PhiProof.core
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T20:41:04.95312+00:00
-- url     : https://prove2.me/submissions/622eb0f2-371b-45ea-a971-e95ca12ad74a

import Mathlib
import Definitions.hex_3b.hex_86.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_EntryAgree
import Definitions.hex_48.hex_11.Def_Formalism_LocalToGlobal_Columns_ChainTw
import Definitions.hex_0a.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ResiduesOfCompletionAtPrimeWithUniformizer
import Definitions.hex_ab.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_CompletionChainLatticeEntriesAgree
import Definitions.hex_95.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ParahoricTestFunctionsAgreeRationalPoints
import Theorems.hex_70.hex_ae.Thm_GlobalTheory_StepData_MaxM_intM
import Theorems.hex_0b.hex_15.Thm_GlobalTheory_StepData_intM_fromBlocks
import Theorems.hex_7d.hex_8d.Thm_GlobalTheory_StepData_parPhi_ne_zero_iff
import Theorems.hex_c4.hex_87.Thm_GlobalTheory_StepData_parPhi_of_mem
import Theorems.hex_24.hex_7b.Thm_GlobalTheory_StepData_valuation_det_of_mem_KO
import Theorems.hex_4b.hex_3d.Thm_GlobalTheory_SymBridge_ComplRes_v_div_q
import Theorems.hex_95.hex_b0.Thm_GlobalTheory_TwBridge_PhiProof_det_lPos
import Theorems.hex_67.hex_37.Thm_GlobalTheory_TwBridge_PhiProof_exists_zPos
import Theorems.hex_f7.hex_eb.Thm_GlobalTheory_TwBridge_PhiProof_lPos_lt
import Theorems.hex_4e.hex_94.Thm_GlobalTheory_TwBridge_PhiProof_le_zPos_inr
import Theorems.hex_6f.hex_29.Thm_GlobalTheory_TwBridge_PhiProof_mem_KO_iff
import Theorems.hex_f2.hex_45.Thm_GlobalTheory_TwBridge_PhiProof_zPos_inl
import Theorems.hex_cd.hex_69.Thm_GlobalTheory_TwBridge_PhiProof_zPos_lt
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory ValuativeRel Matrix Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col GlobalTheory.SplitWeil GlobalTheory.RootEx GlobalTheory.StepData GlobalTheory.TwBridge
noncomputable section
open GlobalTheory GlobalTheory.TwBridge GlobalTheory.TwBridge.PhiProof
open GlobalTheory.SymBridge
variable {E K k : Type} [Field E] [NumberField E] [Field K]
  [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
theorem solution (P : HeightOneSpectrum (𝓞 E)) (q : ℕ) (ι : E →+* k) (ϖ : kˣ) (σ₀ : K →+* ℂ)
    (ξ : (𝓞 E ⧸ P.asIdeal)ˣ →* Kˣ) (δ : kˣ →* ℂˣ) (hC : IsCompl P q ι ϖ) (hU : GlobalTheory.IndefiniteRowSideFullHecke.FramePositiveSum.IsUnif ϖ)
    (hδ : ∀ a (u : kˣ), IntAt P a → IsUnit (redP P a) → (u : k) = ι a → (δ u : ℂ) = (σ₀ (LocE.unitV ξ a))⁻¹)
    {κ l τ j j' r b a : ℕ} (hr : r = κ + l) (hb : b = κ + l + j * τ) (ha : a = κ + l + j' * τ) (M : ℕ → ℕ → E)
    (Y : Matrix (Ix (Fin κ ⊕ Fin l) (Fin τ) j) (Ix (Fin κ ⊕ Fin l) (Fin τ) j') k)
    (hY : ∀ x y, Y x y = ι (M (zPos x) (zPos y))) :
    (((∀ p p', p < b → p' < a → IntAt P (M p p')) ∧
        (∀ p p', r ≤ p → p < b → p' < r → IntAt P (M p p' / (q : E)))) →
      parPhi δ Y = σ₀ (LocE.unitV ξ (Matrix.det (Matrix.of fun s t : Fin r => M s.1 t.1)))) ∧
    (¬ ((∀ p p', p < b → p' < a → IntAt P (M p p')) ∧
        (∀ p p', r ≤ p → p < b → p' < r → IntAt P (M p p' / (q : E)))) → parPhi δ Y = 0) := by
  subst hr hb ha
  have h11 : Y.toBlocks₁₁ = Matrix.of fun x y : Fin κ ⊕ Fin l => ι (M (lPos x) (lPos y)) := by
    ext x y; simp only [toBlocks₁₁, of_apply, hY, zPos_inl]
  have key : ((∃ g ∈ KO k (Fin κ ⊕ Fin l), g.val = Y.toBlocks₁₁) ∧ MaxM Y.toBlocks₂₁ ∧ IntM Y.toBlocks₁₂ ∧
      IntM Y.toBlocks₂₂) ↔
      (((∀ p p', p < κ + l + j * τ → p' < κ + l + j' * τ → IntAt P (M p p')) ∧
        (∀ p p', κ + l ≤ p → p < κ + l + j * τ → p' < κ + l → IntAt P (M p p' / (q : E)))) ∧
        IsUnit (redP P (Matrix.det (Matrix.of fun s t : Fin (κ + l) => M s.1 t.1)))) := by
    rw [h11, mem_KO_iff P q ι ϖ hC hU]
    constructor
    · rintro ⟨⟨hI11, hu⟩, h21, h12, h22⟩
      have hB11 : IntM Y.toBlocks₁₁ := by
        rw [h11]; intro x y
        exact (hC.int _).2 (hI11 _ _ (lPos_lt x) (lPos_lt y))
      have hIY : IntM Y := by
        rw [← fromBlocks_toBlocks Y]; exact intM_fromBlocks.2 ⟨hB11, h12, h21.intM, h22⟩
      refine ⟨⟨fun p p' hp hp' => ?_, fun p p' hp1 hp2 hp' => ?_⟩, hu⟩
      · obtain ⟨x, rfl⟩ := exists_zPos hp
        obtain ⟨y, rfl⟩ := exists_zPos hp'
        have := hIY x y
        rw [hY] at this
        exact (hC.int _).1 this
      · obtain ⟨x, rfl⟩ := exists_zPos hp2
        obtain ⟨y, rfl⟩ := exists_zPos (j := j') (by nlinarith : p' < κ + l + j' * τ)
        rcases x with x0 | x1
        · rw [zPos_inl] at hp1; exact absurd hp1 (not_le.2 (lPos_lt x0))
        rcases y with y0 | y1
        · have := h21 x1 y0
          simp only [toBlocks₂₁, of_apply, hY] at this
          exact (ComplRes.v_div_q hC hU _).1 this
        · exact absurd hp' (not_lt.2 (le_zPos_inr y1))
    · rintro ⟨⟨h1, h2⟩, hu⟩
      have hIY : ∀ x y, Y x y ∈ 𝒪[k] := fun x y => by
        rw [hY]; exact (hC.int _).2 (h1 _ _ (zPos_lt x) (zPos_lt y))
      refine ⟨⟨fun p p' hp hp' => h1 p p' (by omega) (by omega), hu⟩, fun x y => ?_, fun x y => hIY _ _,
        fun x y => hIY _ _⟩
      show valuation k (Y (Sum.inr x) (Sum.inl y)) < 1
      rw [hY]
      refine (ComplRes.v_div_q hC hU _).2 (h2 _ _ (le_zPos_inr x) (zPos_lt _) ?_)
      rw [zPos_inl]; exact lPos_lt y
  constructor
  · intro hc
    by_cases hu : IsUnit (redP P (Matrix.det (Matrix.of fun s t : Fin (κ + l) => M s.1 t.1)))
    · obtain ⟨⟨g, hg, hgv⟩, h21, h12, h22⟩ := key.2 ⟨hc, hu⟩
      rw [parPhi_of_mem δ hg hgv h21 h12 h22]
      have hdet : ((Matrix.GeneralLinearGroup.det g : kˣ) : k) =
          ι (Matrix.det (Matrix.of fun s t : Fin (κ + l) => M s.1 t.1)) := by
        rw [Matrix.GeneralLinearGroup.val_det_apply, hgv, h11, det_lPos]
      have hv := valuation_det_of_mem_KO hg
      rw [Matrix.GeneralLinearGroup.val_det_apply, hgv, h11, det_lPos] at hv
      have hint : IntAt P (Matrix.det (Matrix.of fun s t : Fin (κ + l) => M s.1 t.1)) :=
        (hC.int _).1 ((Valuation.mem_integer_iff _ _).2 hv.le)
      rw [Units.val_inv_eq_inv_val, hδ _ _ hint hu hdet, inv_inv]
    · have h0 : LocE.unitV ξ (Matrix.det (Matrix.of fun s t : Fin (κ + l) => M s.1 t.1)) = 0 := by
        unfold LocE.unitV; rw [dif_neg hu]
      rw [h0, map_zero]
      by_contra hne
      exact hu (key.1 ((parPhi_ne_zero_iff δ).1 hne)).2
  · intro hc
    by_contra hne
    exact hc (key.1 ((parPhi_ne_zero_iff δ).1 hne)).1
