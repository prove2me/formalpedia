-- Prove2me | solution 1 for Formalism.L2.SG.Pf.Mplus_eq_Mint
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T19:09:23.459344+00:00
-- url     : https://prove2.me/submissions/bdb50255-a287-4d08-837f-e47b5b79f953

import Mathlib
import Definitions.hex_54.hex_84.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_Saturated
import Definitions.hex_b0.hex_03.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SaturatedPf
import Theorems.hex_5d.hex_c8.Thm_Formalism_L2_SG_Pf_smul_O
import Theorems.hex_b6.hex_1d.Thm_Formalism_L2_SG_Pf_frame_last_sat
import Theorems.hex_87.hex_d6.Thm_Formalism_L2_SG_Pf_frame_castSucc_sat
import Theorems.hex_0a.hex_28.Thm_Formalism_L2_SG_Pf_mem_gSmul
import Theorems.hex_97.hex_7b.Thm_P2M_Formalism_L2_SG_Pf_le_locP__117d4f548bbf
import Theorems.hex_3e.hex_41.Thm_P2M_Formalism_L2_SG_Pf_locP_le_locP__84d047930c3e
import Theorems.hex_a7.hex_a4.Thm_Formalism_L2_SG_Pf_smul_comm_O
import Theorems.hex_4c.hex_7f.Thm_P2M_Formalism_L2_SG_Pf_localization_mono__4692a192cae6
import Theorems.hex_83.hex_43.Thm_Formalism_L2_SG_Pf_UU_eq
import Theorems.hex_fc.hex_65.Thm_Formalism_L2_SG_Pf_mem_Apart_of_Xplus
import Theorems.hex_6c.hex_cb.Thm_Formalism_L2_SG_Pf_Apart_le_Xplus
import Theorems.hex_4e.hex_55.Thm_Formalism_L2_SG_Pf_frame_mem_locP_Apart
import Theorems.hex_f9.hex_89.Thm_Formalism_L2_SG_Pf_frameAct_mem
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus



set_option autoImplicit false
noncomputable section
open scoped Classical
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.TermDef Formalism.L2.SG.Saturated
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ} {T T' : E}
variable (g : ℕ) (Λ : Submodule (𝓞 E) S.V) (F : LFlag S r T) (F' : LFlag S r T')
namespace Formalism.L2.SG.Pf
theorem _root_.solution (hL : IsLift Λ F) (hF : IsFixedConv Λ g F) (hL' : IsLift Λ F') (hF' : IsFixedConv Λ g F')
    (P : HeightOneSpectrum (𝓞 E)) (hg : (g : 𝓞 E) ∈ P.asIdeal) (ξ : Matrix (Fin (r + 1)) (Fin (r + 1)) (𝓞 E))
    (hξ : AdmWit Λ g F F' ξ) :
    (haveI := P.isPrime; Formalism.HermitianLatticesTheory.localization₂ P.asIdeal (Mplus Λ g F F' ξ) =
      Formalism.HermitianLatticesTheory.localization₂ P.asIdeal (Mint Λ g F F')) := by
  have := P.isPrime
  have hfA := frame_mem_locP_Apart hL hF P hg
  have hfA' := frame_mem_locP_Apart hL' hF' P hg
  have hAM : Apart Λ F ≤ Mplus Λ g F F' ξ := by
    refine sup_le (fun v hv => Submodule.subset_span (Or.inl (Or.inl hv))) ?_
    rw [Submodule.span_le, Set.singleton_subset_iff]
    exact Submodule.subset_span (Or.inl (Or.inr rfl))
  have hAMi : Apart Λ F ≤ Mint Λ g F F' := fun v hv => Submodule.subset_span (Or.inl hv)
  apply le_antisymm
  · apply locP_le_locP'
    rw [Mplus, Submodule.span_le]
    rintro v ((hv | hv) | ⟨b, rfl⟩)
    · exact le_locP' _ _ (hAMi (Submodule.mem_sup_left hv))
    · rw [Set.mem_singleton_iff] at hv
      subst hv
      exact le_locP' _ _ (hAMi (Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)))
    · obtain ⟨s, hs, hw⟩ := hξ.2.2 b P hg
      have hU : frame F' b - frameAct (frame F) ξ b ∈ Formalism.HermitianLatticesTheory.localization₂ P.asIdeal (UU Λ F F') := by
        rw [UU_eq]
        refine Submodule.sub_mem _ (localization_mono' le_sup_right (hfA' b)) ?_
        exact localization_mono' le_sup_left (frameAct_mem hfA ξ b)
      obtain ⟨t, ht, htU⟩ := hU
      refine ⟨t * s, P.asIdeal.primeCompl.mul_mem ht hs, Submodule.subset_span (Or.inr ⟨(t * s) • (frame F' b -
        frameAct (frame F) ξ b), ⟨?_, ?_⟩, ?_⟩)⟩
      · rw [mul_comm, mul_smul]; exact Submodule.smul_mem _ _ htU
      · rw [mul_smul]; exact Submodule.smul_mem _ _ hw
      · exact (smul_comm_O _ _ _).symm
  · apply locP_le_locP'
    rw [Mint, Submodule.span_le]
    rintro v (hv | ⟨w, ⟨hwU, hwg⟩, rfl⟩)
    · exact le_locP' _ _ (hAM hv)
    · by_cases hg0 : (g : E) = 0
      · simp only [hg0, inv_zero, zero_smul, SetLike.mem_coe]
        exact Submodule.zero_mem _
      set K : Submodule (𝓞 E) S.V :=
        Submodule.span (𝓞 E) (Set.range fun b => frame F' b - frameAct (frame F) ξ b) with hK
      have hKM : ∀ k ∈ K, (g : E)⁻¹ • k ∈ Mplus Λ g F F' ξ := by
        intro k hk
        induction hk using Submodule.span_induction with
        | mem x hx =>
          obtain ⟨b, rfl⟩ := hx
          exact Submodule.subset_span (Or.inr ⟨b, rfl⟩)
        | zero => simp
        | add x y _ _ hx hy => rw [smul_add]; exact Submodule.add_mem _ hx hy
        | smul o x _ hx => rw [← smul_comm_O]; exact Submodule.smul_mem _ _ hx
      have hKg : K ≤ Formalism.HermitianLatticesTheory.localization₂ P.asIdeal (Ideal.span {(g : 𝓞 E)} • Λ) := by
        rw [hK, Submodule.span_le]
        rintro _ ⟨b, rfl⟩
        exact hξ.2.2 b P hg
      have hf'KA : ∀ b, frame F' b ∈ Formalism.HermitianLatticesTheory.localization₂ P.asIdeal (K ⊔ Apart Λ F) := by
        intro b
        have : frame F' b = (frame F' b - frameAct (frame F) ξ b) + frameAct (frame F) ξ b := by abel
        rw [this]
        refine Submodule.add_mem _ (le_locP' _ _ (Submodule.mem_sup_left (Submodule.subset_span ⟨b, rfl⟩))) ?_
        exact localization_mono' le_sup_right (frameAct_mem hfA ξ b)
      have hUKA : UU Λ F F' ≤ Formalism.HermitianLatticesTheory.localization₂ P.asIdeal (K ⊔ Apart Λ F) := by
        rw [UU_eq]
        refine sup_le (fun v hv => le_locP' _ _ (Submodule.mem_sup_right hv)) (sup_le ?_ ?_)
        · obtain ⟨c, -, hc1, heq⟩ := hF'.1 P
          refine (le_locP' P.asIdeal _).trans ?_
          rw [heq]
          refine locP_le_locP' ?_
          rw [Submodule.span_le]
          rintro _ ⟨i, rfl⟩
          simp only [hc1 hg i, one_smul]
          have := hf'KA (Fin.castSucc i)
          rwa [frame_castSucc_sat] at this
        · rw [Submodule.span_le, Set.singleton_subset_iff, hL'.2]
          have := hf'KA (Fin.last r)
          rwa [frame_last_sat] at this
      obtain ⟨s₁, hs₁, hs₁w⟩ := hUKA hwU
      obtain ⟨k, hk, a, ha, hka⟩ := Submodule.mem_sup.1 hs₁w
      obtain ⟨s₂, hs₂, hs₂k⟩ := hKg hk
      have hs₂a : s₂ • a ∈ Ideal.span {(g : 𝓞 E)} • Λ := by
        have : s₂ • a = s₂ • (s₁ • w) - s₂ • k := by rw [← hka, smul_add]; abel
        rw [this]
        exact Submodule.sub_mem _ (Submodule.smul_mem _ _ (Submodule.smul_mem _ _ hwg)) hs₂k
      obtain ⟨l, hl, hgl⟩ := (mem_gSmul g Λ _).1 hs₂a
      have hgE : (((g : 𝓞 E)) : E) = (g : E) := by simp
      have hla : l = (g : E)⁻¹ • (s₂ • a) := by
        rw [← hgl, smul_O (g : 𝓞 E), hgE, smul_smul, inv_mul_cancel₀ hg0, one_smul]
      have hlA : l ∈ Apart Λ F := by
        refine mem_Apart_of_Xplus hL hF hl ?_
        rw [hla]
        exact Submodule.smul_mem _ _ (Submodule.smul_of_tower_mem _ _ (Apart_le_Xplus hL a ha))
      refine ⟨s₂ * s₁, P.asIdeal.primeCompl.mul_mem hs₂ hs₁, ?_⟩
      have : (s₂ * s₁) • ((g : E)⁻¹ • w) = s₂ • ((g : E)⁻¹ • k) + l := by
        rw [hla, mul_smul, smul_comm_O s₁, ← hka, smul_add, smul_add, smul_comm_O s₂ _ a]
      rw [this]
      exact Submodule.add_mem _ (Submodule.smul_mem _ _ (hKM k hk)) (hAM hlA)
end Formalism.L2.SG.Pf
