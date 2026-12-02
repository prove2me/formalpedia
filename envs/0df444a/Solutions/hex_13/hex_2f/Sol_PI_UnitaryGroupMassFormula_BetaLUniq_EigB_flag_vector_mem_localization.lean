-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.BetaLUniq.EigB.flag_vector_mem_localization
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-02T11:18:54.94073+00:00
-- url     : https://prove2.me/submissions/c3e88364-9f6b-4c2a-865f-dea249895b76

import Mathlib
import Definitions.hex_49.hex_58.Def_Formalism_PeriodIntegrals_BetaLUniq
import Definitions.hex_fd.hex_02.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BetaUniqueness_Lemmas
import Definitions.hex_18.hex_98.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BetaUniqueness_EqZeroOfNormLtOne
import Definitions.hex_6f.hex_4f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BetaUniqueness_FlagVectorMemLocalization
import Theorems.hex_fe.hex_5d.Thm_PI_UnitaryGroupMassFormula_BetaLUniq_EigB_localization_mono
import Theorems.hex_08.hex_e7.Thm_PI_UnitaryGroupMassFormula_BetaLUniq_EigB_e_mem_Xsp
import Theorems.hex_2f.hex_a9.Thm_PI_UnitaryGroupMassFormula_BetaLUniq_EigB_e_mem_loc
import Theorems.hex_20.hex_17.Thm_PI_UnitaryGroupMassFormula_BetaLUniq_EigB_coe_smul
import Theorems.hex_55.hex_12.Thm_PI_UnitaryGroupMassFormula_BetaLUniq_EigB_frame_castSucc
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
import Theorems.hex_87.hex_ea.Thm_Reformulated_AutPerF_PFlat_coe_smul
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_e3.hex_90.Thm_Reformulated_AutPerF_tateModule_coe_smul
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
open NumberField Module Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat IsDedekindDomain
open PI.UnitaryGroupMassFormula.BetaLUniq.EigA
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.BetaLUniq PI.UnitaryGroupMassFormula.BetaLUniq.EigB
variable {E : Type} [Field E] [NumberField E] [StarRing E]
variable {S : HSpace E}
variable (Λ : Submodule (𝓞 E) S.V)
variable {Λ}
namespace PI.UnitaryGroupMassFormula.BetaLUniq.EigB
theorem _root_.solution {g r : ℕ} {T T' : E} {F : LFlag S r T} {F' : LFlag S r T'}
    {ξ : Matrix (Fin (r + 1)) (Fin (r + 1)) (𝓞 E)} (hFC : IsFixedConv Λ g F) (hA : AdmWit Λ g F F' ξ)
    (Q : HeightOneSpectrum (𝓞 E)) (hgQ : (g : 𝓞 E) ∈ Q.asIdeal) (a : Fin r)
    (ih : ∀ c : Fin r, c.val < a.val → F.fl.e c ∈
      (haveI := Q.isPrime; Formalism.HermitianLatticesTheory.localization₂ Q.asIdeal (Ideal.span {(g : 𝓞 E)} • Λ ⊔ XLam Λ F'))) :
    haveI := Q.isPrime;
    F.fl.e a ∈ Formalism.HermitianLatticesTheory.localization₂ Q.asIdeal (Ideal.span {(g : 𝓞 E)} • Λ ⊔ XLam Λ F') := by
  have := Q.isPrime
  set N := Formalism.HermitianLatticesTheory.localization₂ Q.asIdeal (Ideal.span {(g : 𝓞 E)} • Λ ⊔ XLam Λ F') with hN
  have hgΛ : Formalism.HermitianLatticesTheory.localization₂ Q.asIdeal (Ideal.span {(g : 𝓞 E)} • Λ) ≤ N :=
    localization_mono _ le_sup_left
  have heΛ : ∀ c : Fin r, F.fl.e c ∈ Formalism.HermitianLatticesTheory.localization₂ Q.asIdeal Λ := fun c =>
    localization_mono _ inf_le_left (e_mem_loc hFC Q hgQ c)
  set b : Fin (r + 1) := Fin.castSucc a with hb
  let term : Fin (r + 1) → S.V := fun c => ((ξ c b : 𝓞 E) : E) • frame F c
  have hlast : ξ (Fin.last r) b = 0 := hA.1 _ _ (Fin.castSucc_lt_last a)
  have hterm_loc : ∀ c, term c ∈ Formalism.HermitianLatticesTheory.localization₂ Q.asIdeal Λ := by
    intro c
    induction c using Fin.lastCases with
    | last => simp [term, hlast]
    | cast c' =>
      simp only [term, frame_castSucc, coe_smul]
      exact Submodule.smul_mem _ _ (heΛ c')
  have hterm_N : ∀ c ∈ Finset.univ.erase b, term c ∈ N := by
    intro c hc
    have hcb : c ≠ b := Finset.ne_of_mem_erase hc
    induction c using Fin.lastCases with
    | last => simp [term, hlast]
    | cast c' =>
      have hc' : c' ≠ a := fun h => hcb (by rw [h])
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hc') with h | h
      · simp only [term, frame_castSucc, coe_smul]
        exact Submodule.smul_mem _ _ (ih c' h)
      · have : ξ (Fin.castSucc c') b = 0 := hA.1 _ _ (by
          rw [hb]; exact Fin.castSucc_lt_castSucc_iff.mpr (Fin.lt_def.mpr h))
        simp [term, this]
  have hsum : frameAct (frame F) ξ b = F.fl.e a + ∑ c ∈ Finset.univ.erase b, term c := by
    have h1 := Finset.add_sum_erase Finset.univ term (Finset.mem_univ b)
    have h2 : term b = F.fl.e a := by
      simp [term, hb, hA.2.1, frame_castSucc]
    rw [h2] at h1
    rw [h1]
    rfl
  have hd : frame F' b - frameAct (frame F) ξ b ∈
      Formalism.HermitianLatticesTheory.localization₂ Q.asIdeal (Ideal.span {(g : 𝓞 E)} • Λ) := hA.2.2 b Q hgQ
  have hfa_loc : frameAct (frame F) ξ b ∈ Formalism.HermitianLatticesTheory.localization₂ Q.asIdeal Λ :=
    Submodule.sum_mem _ (fun c _ => hterm_loc c)
  have he'_loc : frame F' b ∈ Formalism.HermitianLatticesTheory.localization₂ Q.asIdeal Λ := by
    have h3 : frame F' b = frameAct (frame F) ξ b + (frame F' b - frameAct (frame F) ξ b) := by abel
    rw [h3]
    exact Submodule.add_mem _ hfa_loc (localization_mono _ (Submodule.smul_le_right) hd)
  have he'_N : frame F' b ∈ N := by
    obtain ⟨s, hs, hsx⟩ := he'_loc
    refine ⟨s, hs, Submodule.mem_sup_right ⟨hsx, ?_⟩⟩
    show s • frame F' b ∈ Xsp F'
    rw [frame_castSucc]
    exact Submodule.smul_of_tower_mem _ s (e_mem_Xsp F' a)
  have hfin : F.fl.e a = frame F' b - (frame F' b - frameAct (frame F) ξ b) -
      ∑ c ∈ Finset.univ.erase b, term c := by
    rw [hsum]; abel
  rw [hfin]
  exact Submodule.sub_mem _ (Submodule.sub_mem _ he'_N (hgΛ hd)) (Submodule.sum_mem _ hterm_N)
end PI.UnitaryGroupMassFormula.BetaLUniq.EigB
