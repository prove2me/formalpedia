-- Prove2me | solution 1 for MassDataIdxSteps.adq_col_cong
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T18:08:28.596728+00:00
-- url     : https://prove2.me/submissions/b0c28780-b38e-47f5-97c3-a95dc06ce314

import Definitions.hex_f9.hex_ab.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_SecondCoordsProjectionOrth
import Definitions.hex_9d.hex_19.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_SecondCoordsCongruentMod
import Theorems.hex_a0.hex_18.Thm_MassDataIdxSteps_firstCoords_congruent_mod
import Theorems.hex_15.hex_e1.Thm_MassDataIdxSteps_secondCoords_congruent_mod
import Theorems.hex_20.hex_ab.Thm_MassDataIdxSteps_adq_ref_lat
import Theorems.hex_8b.hex_ae.Thm_MassDataIdxSteps_adq_F_lat
import Theorems.hex_62.hex_c9.Thm_MassDataIdxSteps_adq_Z_lat
import Theorems.hex_95.hex_80.Thm_MassDataIdxSteps_adq_tau_inv
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_1d.hex_07.Thm_MassDataIdxSteps_adq_dotG
import Theorems.hex_97.hex_e5.Thm_MassDataIdxSteps_adq_e_cong
import Theorems.hex_05.hex_42.Thm_MassDataIdxSteps_adq_f_cong
import Theorems.hex_8f.hex_ef.Thm_MassDataIdxSteps_adq_pairM
import Theorems.hex_0b.hex_93.Thm_MassDataIdxSteps_adq_z_cong
import Theorems.hex_c4.hex_ac.Thm_MassDataIdxSteps_fin_dir
import Theorems.hex_db.hex_ab.Thm_MassDataIdxSteps_latCrd_of
import Theorems.hex_b4.hex_31.Thm_PIW_MassDataColumns_inG_add
import Theorems.hex_d7.hex_ce.Thm_PIW_MassDataColumns_inG_g_mul
import Theorems.hex_94.hex_97.Thm_PIW_MassDataColumns_inG_mul_int
import Theorems.hex_21.hex_d6.Thm_PIW_MassDataColumns_inG_sub
import Theorems.hex_85.hex_25.Thm_PIW_MassDataColumns_inG_sum
import Theorems.hex_13.hex_59.Thm_PIW_MassDataColumns_inG_zero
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
open MassDataIdxSteps
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.Measures Formalism.L2.SG.TypedSets MeasureTheory NumberField
  IsDedekindDomain Formalism.BasicNotions Formalism.L2.SG.HidaSetting Formalism.L2.SG.AdBridge MassDataIdxStIm MassDataIdxRed MassDataIdxSpl Matrix
  MassDataIdxFrA MassDataIdxAdA PIW.MassDataColumns
open scoped TensorProduct
variable {D : D7} (X : HidaSetting D) (hb : AdBridgeIso X.B.I) (u : D.what₂.Word) (p : TypX X)
  (θ : TpX X p ≃ₐ[FpX X p] FpX X p × FpX X p) (Q : GL (IdxD D) (FpX X p))
namespace MassDataIdxSteps
theorem _root_.solution (hθ : IsSplitEquiv X p θ) (hL : LatBasis X p θ (reindex₂ X p Q)) (t s : IdxD D) :
    InG X p (adqCol X hb u p θ Q t s - crd1 X p θ Q (adqRef X hb u p t) s) := by
  rcases t with a | ((i | v) | c)
  · exact firstCoords_congruent_mod X p θ Q hL _ _ (adq_e_cong X hb u p a) s
  · set y := crd1 X p θ Q (adqM X hb u p *ᵥ PI.FinKW.vecV X.B.I p.1 (X.bw i)) with hy
    have hyi : ∀ j, y j ∈ OvA X p := fun j => ((latCrd_of X p θ Q hL _).1 (adq_ref_lat X hb u p (MassDataIdxStIm.wI i))).1 j
    have hca : ∀ a, InG X p (crd2 X p θ Q (adqE X p a) ⬝ᵥ y) := by
      intro a
      have h1 := adq_dotG X p (a := crd2 X p θ Q (adqE X p a)) (a' := crd2 X p θ Q (adqRef X hb u p (Sum.inl a)))
        (b := y) (b' := y) (fun j => ((latCrd_of X p θ Q hL _).1 (adq_ref_lat X hb u p _)).2 j) hyi
        (secondCoords_congruent_mod X p θ Q hL _ _ (adq_e_cong X hb u p a)) (fun j => by rw [sub_self]; exact inG_zero)
      have h2 : crd2 X p θ Q (adqRef X hb u p (Sum.inl a)) ⬝ᵥ y =
          crd2 X p θ Q (PI.FinKW.vecV X.B.I p.1 (X.e0 a)) ⬝ᵥ crd1 X p θ Q (PI.FinKW.vecV X.B.I p.1 (X.bw i)) :=
        adq_pairM X hb u p θ Q hθ _ _
      obtain ⟨z, hz⟩ := fin_dir X p θ Q hθ hL _ _ ((X.weightVectorsIntegral i).2.2 a).1
      rw [h2, hz] at h1
      have h3 := inG_add h1 (inG_g_mul (X := X) (p := p) z)
      rwa [sub_add_cancel] at h3
    have hcz : InG X p (crd2 X p θ Q (adqZ X u p) ⬝ᵥ y) := by
      have h1 := adq_dotG X p (a := crd2 X p θ Q (adqZ X u p)) (a' := crd2 X p θ Q (adqRef X hb u p zI))
        (b := y) (b' := y) (fun j => ((latCrd_of X p θ Q hL _).1 (adq_ref_lat X hb u p _)).2 j) hyi
        (secondCoords_congruent_mod X p θ Q hL _ _ (adq_z_cong X hb u p)) (fun j => by rw [sub_self]; exact inG_zero)
      have h2 : crd2 X p θ Q (adqRef X hb u p zI) ⬝ᵥ y =
          crd2 X p θ Q (PI.FinKW.vecV X.B.I p.1 X.z0) ⬝ᵥ crd1 X p θ Q (PI.FinKW.vecV X.B.I p.1 (X.bw i)) :=
        adq_pairM X hb u p θ Q hθ _ _
      obtain ⟨z, hz⟩ := fin_dir X p θ Q hθ hL _ _ (X.weightVectorsIntegral i).1
      rw [h2, hz] at h1
      have h3 := inG_add h1 (inG_g_mul (X := X) (p := p) z)
      rwa [sub_add_cancel] at h3
    have hti := (adq_tau_inv X hb u p θ Q hθ hL).1
    have e : adqCol X hb u p θ Q (Sum.inr (Sum.inl (Sum.inl i))) s -
        crd1 X p θ Q (adqRef X hb u p (Sum.inr (Sum.inl (Sum.inl i)))) s =
        0 - (∑ a, (crd2 X p θ Q (adqE X p a) ⬝ᵥ y) * crd1 X p θ Q (adqF X p a) s +
          (crd1 X p θ Q (adqZ X u p) s * (adqTau X u p θ Q)⁻¹) * (crd2 X p θ Q (adqZ X u p) ⬝ᵥ y)) := by
      show adqProj X u p θ Q y s - y s = _
      simp only [adqProj, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rw [e]
    refine inG_sub inG_zero (inG_add (inG_sum _ _ fun a _ => ?_) (inG_mul_int _ ?_ hcz))
    · rw [mul_comm]
      exact inG_mul_int _ (((latCrd_of X p θ Q hL _).1 (adq_F_lat X hb u p a)).1 s) (hca a)
    · exact (OvA X p).mul_mem _ _ (((latCrd_of X p θ Q hL _).1 (adq_Z_lat X hb u p)).1 s) hti
  · exact firstCoords_congruent_mod X p θ Q hL _ _ (adq_z_cong X hb u p) s
  · exact firstCoords_congruent_mod X p θ Q hL _ _ (adq_f_cong X hb u p (Fin.rev c)) s
end MassDataIdxSteps
