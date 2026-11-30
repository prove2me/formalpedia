-- Prove2me | solution 1 for P2M_FubiniStudyChowHeightFormula__Adr_ring_trunc_a089fa128aa7
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T08:34:35.91884+00:00
-- url     : https://prove2.me/submissions/823499c1-80f6-4dc8-8f51-93a562d343b9

import Mathlib
import Definitions.hex_2f.hex_6f.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_DividedPowerAlgebras_ExistsDividedPowersAug
import Definitions.hex_ee.hex_ed.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_DividedPowerAlgebras_FilIsSubDPIdeal
import Definitions.hex_6e.hex_12.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_DividedPowerAlgebras_RingTrunc
import Theorems.hex_70.hex_bb.Thm_P2M_FubiniStudyChowHeightFormula__Adr_ExtDP_of_eq_17840e5d4891
import Theorems.hex_ad.hex_b1.Thm_GlobalTheory_CatCoh_H1_mk_surjective
import Theorems.hex_4f.hex_f3.Thm_GlobalTheory_CatCoh_H2_mk_surjective
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_e4.hex_f5.Thm_GlobalTheory_Serre_mulChar_tmul
import Theorems.hex_b8.hex_6d.Thm_P2M_FubiniStudyChowHeightFormula__Adr_Fil_exists_quot_0ebf9d2ca83d
import Theorems.hex_37.hex_06.Thm_P2M_FubiniStudyChowHeightFormula__Adr_Fil_fil_isSubDPIdeal_36021c4ade59
import Theorems.hex_7f.hex_f9.Thm_P2M_FubiniStudyChowHeightFormula__Adr_Fil_fil_le_map_fil_9662c80eff6a
import Theorems.hex_d5.hex_b4.Thm_P2M_FubiniStudyChowHeightFormula__Adr_Fil_map_fil_le_414bebbff883
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Serre.IsTensor.ofRetract_tmul
attribute [local simp] GlobalTheory.Serre.mulChar_tmul



set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open DividedPowers GlobalTheory.Cris GlobalTheory.PDA
open FubiniStudyChowHeightFormula₂ FubiniStudyChowHeightFormula₂.Adr
variable {R B : Type} [CommRing R] [CommRing B] {I : Ideal R} {J : Ideal B}
namespace FubiniStudyChowHeightFormula₂.Adr
theorem _root_.solution (κ : DividedPowers I) (f : R →+* B) (δ : DividedPowers J) (h : ExtDP κ f δ) (n : ℕ)
    (hn : 1 ≤ n) : ∃ (A : Type) (_ : CommRing A) (a : B →+* A) (JA : Ideal A) (θ : DividedPowers JA),
      IsDPMorphism δ θ a ∧ IsLev θ n ∧ ExtDP κ (a.comp f) θ ∧ Function.Surjective a ∧
      ∀ (C : Type) [CommRing C] (L : Ideal C) (η : DividedPowers L), IsLev η n → ∀ g : B →+* C,
        IsDPMorphism δ η g → ∃ G : A →+* C, IsDPMorphism θ η G ∧ G.comp a = g := by
  obtain ⟨δ', h₁, h₂⟩ := h
  have hsub := Fil.fil_isSubDPIdeal δ n hn
  obtain ⟨θ, hθ, huniv⟩ := Fil.exists_quot δ (fil δ n) hsub
  have hsub' : δ'.IsSubDPIdeal (fil δ n) := by
    refine ⟨hsub.isSubideal.trans le_sup_left, ?_⟩
    intro m hm j hj
    have hjJ : j ∈ J := hsub.isSubideal hj
    have hj' := h₁.dpow_comp (n := m) j hjJ
    simp only [RingHom.id_apply] at hj'
    rw [hj']
    exact hsub.dpow_mem m hm hj
  obtain ⟨δ'', hδ'', -⟩ := Fil.exists_quot δ' (fil δ n) hsub'
  refine ⟨B ⧸ fil δ n, inferInstance, Ideal.Quotient.mk _, _, θ, hθ, ?_, ?_, Ideal.Quotient.mk_surjective, ?_⟩
  · show fil θ n = ⊥
    apply eq_bot_iff.mpr
    refine (Fil.fil_le_map_fil B J δ _ _ θ _ hθ rfl n).trans ?_
    rw [Ideal.map_quotient_self]
  · refine ExtDP.of_eq δ'' ?_ ?_ ?_
    · rw [Ideal.map_sup, Ideal.map_map]
    · apply huniv
      have hc := IsDPMorphism.comp δ'' hδ'' h₁
      simpa using hc
    · exact IsDPMorphism.comp δ'' hδ'' h₂
  · intro C _ L η hη g hg
    have hker : ∀ x ∈ fil δ n, g x = 0 := by
      intro x hx
      have h3 : g x ∈ fil η n := Fil.map_fil_le δ η g hg n (Ideal.mem_map_of_mem g hx)
      rw [show fil η n = ⊥ from hη] at h3
      exact (Ideal.mem_bot).mp h3
    refine ⟨Ideal.Quotient.lift _ g hker, ?_, Ideal.Quotient.lift_comp_mk _ g hker⟩
    apply huniv
    rw [Ideal.Quotient.lift_comp_mk]
    exact hg
end FubiniStudyChowHeightFormula₂.Adr
