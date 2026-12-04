-- Prove2me | solution 1 for Formalism.L2.SG.Pf.Carrier.JointQuot.stVKer_of_fix
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T07:48:55.377888+00:00
-- url     : https://prove2.me/submissions/bdeb9bf5-bac0-4c16-93b8-48fb2b77470f

import Mathlib
import Definitions.hex_6b.hex_3f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CarrierJointQuotStVGeo
import Definitions.hex_63.hex_68.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CarrierJointQuotStVKer
import Theorems.hex_43.hex_76.Thm_Formalism_L2_SG_Pf_Carrier_JointQuot_ptPar_lt_of_blk
import Theorems.hex_5f.hex_51.Thm_Formalism_DoubleCosetMeasures_P_Phase_blk_revF
import Theorems.hex_30.hex_99.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_revF
import Theorems.hex_c2.hex_12.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_val
import Theorems.hex_29.hex_6d.Thm_Formalism_FourierDecayAlt_P_A5x5_mv_apply
import Theorems.hex_83.hex_aa.Thm_Formalism_FrobeniusOrbits_DiscrB_rdE
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_66.hex_23.Thm_Formalism_L2_Host_ActsAs_snd
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_8b.hex_1d.Thm_Formalism_L2_SG_Pf_Carrier_JointQuot_blkOf_mono
import Theorems.hex_bc.hex_74.Thm_Formalism_L2_SG_Pf_Carrier_JointQuot_famSc_one
import Theorems.hex_f1.hex_bf.Thm_Formalism_L2_SG_Pf_Carrier_JointQuot_flag_expand
import Theorems.hex_4d.hex_16.Thm_Formalism_L2_SG_Pf_Carrier_JointQuot_hJ_smul_r
import Theorems.hex_d4.hex_fa.Thm_Formalism_L2_SG_Pf_Carrier_JointQuot_nV_inv
import Theorems.hex_dd.hex_e8.Thm_Formalism_L2_SG_Pf_Carrier_JointQuot_ptEntry_eq
import Theorems.hex_1f.hex_b5.Thm_Formalism_L2_SG_Pf_Carrier_JointQuot_ptPar_invol
import Theorems.hex_6c.hex_b8.Thm_Formalism_L2_SG_Pf_Carrier_JointQuot_ptPar_lt
import Theorems.hex_55.hex_cc.Thm_Formalism_L2_SG_Pf_Carrier_JointQuot_ptSc_ne
import Theorems.hex_48.hex_f7.Thm_Formalism_L2_SG_Pf_Carrier_JointQuot_rdE_pos_c
import Theorems.hex_80.hex_a1.Thm_Formalism_L2_SG_Pf_Carrier_JointQuot_relA_loc
import Theorems.hex_85.hex_2b.Thm_Formalism_L2_SG_PoincareInHH_Cut_hJ_crd
import Theorems.hex_f1.hex_5c.Thm_Formalism_L2_SG_PoincareInHH_Cut_hT_f_e
import Theorems.hex_22.hex_57.Thm_Formalism_L2_SG_RealObj_InfCut_JacobianCoordinates_JL_hJ_adj
import Theorems.hex_88.hex_d0.Thm_Formalism_L2_SG_RealObj_InfCut_ProductExactness_hJ_smul_r
import Theorems.hex_73.hex_76.Thm_Formalism_L2_S_ptEquiv_apply
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_8e.hex_00.Thm_Formalism_MainNotions_LowestKTypeMultiplicity_Smooth2_congr
import Theorems.hex_7b.hex_62.Thm_Formalism_MainNotions_S_LevR_Ctx_IsEePM_sum
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_e8.hex_47.Thm_Formalism_SL_P_SphereChartDerivatives_sn_cast
import Theorems.hex_90.hex_4e.Thm_Formalism_SL_P_SphereChartDerivatives_sn_last
import Theorems.hex_24.hex_4b.Thm_P2M_Formalism_BasicNotions_Examples__Tame_Near_congr_94ffc6fcca87
import Theorems.hex_4a.hex_de.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
import Theorems.hex_23.hex_10.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
import Theorems.hex_5e.hex_7e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
import Theorems.hex_cd.hex_a5.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
import Theorems.hex_b6.hex_ed.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
import Theorems.hex_69.hex_0e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
import Theorems.hex_71.hex_6c.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
import Theorems.hex_b7.hex_d0.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
import Theorems.hex_e9.hex_ef.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
import Theorems.hex_3c.hex_4d.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
import Theorems.hex_a7.hex_79.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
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
attribute [local simp] Formalism.DoubleCosetMeasures.P.Phase.blk_revF
attribute [local simp] Formalism.DoubleCosetMeasures.P.Phase.revF_revF
attribute [local simp] Formalism.DoubleCosetMeasures.P.Phase.revF_val
attribute [local simp] Formalism.FourierDecayAlt.P.A5x5.mv_apply
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
attribute [local simp] Formalism.L2.S.ptEquiv_apply
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Formalism.SL.P.SphereChartDerivatives.sn_cast
attribute [local simp] Formalism.SL.P.SphereChartDerivatives.sn_last
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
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


section
noncomputable section
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S
open scoped ENNReal ComplexConjugate
open Matrix
namespace Formalism.L2.SG.Pf.Carrier.JointQuot
open Formalism.L2.SG.RealObj
variable {D : D7}
attribute [local instance] Formalism.BasicNotions.Host.cmStar
private theorem flag_fix_lemma {n r : ℕ} (ε : Fin n → Bool) (e f : Fin r → Fin n → ℂ) (z z' : Fin n → ℂ)
    (hfe : ∀ a b, Formalism.L2.SG.HidaSetting.hJ ε (f a) (e b) = if b = a then 1 else 0)
    (hfz : ∀ a, Formalism.L2.SG.HidaSetting.hJ ε (f a) z = 0) (hfz' : ∀ a, Formalism.L2.SG.HidaSetting.hJ ε (f a) z' = 0)
    (S Si G T : Matrix (Fin n) (Fin n) ℂ) (hSi : Formalism.L2.SG.HidaSetting.InS e z Si)
    (hT : Formalism.L2.SG.HidaSetting.InS e z' T)
    (hadj : ∀ x y, Formalism.L2.SG.HidaSetting.hJ ε x (S *ᵥ y) = Formalism.L2.SG.HidaSetting.hJ ε (Si *ᵥ x) y)
    (hrel : S * G = G * T) (π : Fin (r + 1) → Fin (r + 1)) (hπ : ∀ a, π (π a) = a)
    (hZ : ∀ c b, Zhat ε (fam e z) (fam e z') G c b ≠ 0 ↔ c = π b)
    (hfree : ∀ (c : Fin r) (b : Fin (r + 1)), c.castSucc < b →
      π c.castSucc < π b ∨ Formalism.L2.SG.HidaSetting.hJ ε (f c) (T *ᵥ fam e z' b) = 0) :
    (∀ b, T *ᵥ fam e z' b = fam e z' b) ∧ (∀ a, Si *ᵥ fam e z a = fam e z a) := by
  have hA := relA_loc ε e f z z' hfe hfz hfz' S Si G T hSi hT hadj hrel
  have hTc : ∀ (c : Fin r) (b : Fin (r + 1)), c.castSucc < b →
      Formalism.L2.SG.HidaSetting.hJ ε (f c) (T *ᵥ fam e z' b) = 0 := by
    intro c b hcb
    rcases hfree c b hcb with hlt | h0
    · have h := hA (π c.castSucc) b
      have hL : (∑ c' : Fin r, if c'.castSucc < π c.castSucc then
          conj (Formalism.L2.SG.HidaSetting.hJ ε (f c') (Si *ᵥ fam e z (π c.castSucc))) * Zhat ε (fam e z) (fam e z') G c'.castSucc b
          else 0) = 0 := by
        apply Finset.sum_eq_zero
        intro c' _
        split_ifs with h1
        · have hz : Zhat ε (fam e z) (fam e z') G c'.castSucc b = 0 := by
            by_contra hne
            rw [(hZ _ _).1 hne] at h1
            exact lt_irrefl _ (lt_trans h1 hlt)
          rw [hz, mul_zero]
        · rfl
      have hR : (∑ c' : Fin r, if c'.castSucc < b then
          Formalism.L2.SG.HidaSetting.hJ ε (f c') (T *ᵥ fam e z' b) * Zhat ε (fam e z) (fam e z') G (π c.castSucc) c'.castSucc else 0) =
          Formalism.L2.SG.HidaSetting.hJ ε (f c) (T *ᵥ fam e z' b) * Zhat ε (fam e z) (fam e z') G (π c.castSucc) c.castSucc := by
        rw [Finset.sum_eq_single c]
        · rw [if_pos hcb]
        · intro c' _ hc'
          split_ifs
          · have hz : Zhat ε (fam e z) (fam e z') G (π c.castSucc) c'.castSucc = 0 := by
              by_contra hne
              have h2 := (hZ _ _).1 hne
              have h3 : c.castSucc = c'.castSucc := by rw [← hπ c.castSucc, h2, hπ]
              exact hc' (Fin.castSucc_injective _ h3).symm
            rw [hz, mul_zero]
          · rfl
        · intro h; exact absurd (Finset.mem_univ c) h
      rw [hL, hR] at h
      exact (mul_eq_zero.1 h.symm).resolve_right ((hZ _ _).2 rfl)
    · exact h0
  have hSc : ∀ (c : Fin r) (a : Fin (r + 1)), c.castSucc < a →
      Formalism.L2.SG.HidaSetting.hJ ε (f c) (Si *ᵥ fam e z a) = 0 := by
    intro c a hca
    have h := hA a (π c.castSucc)
    have hR : (∑ c' : Fin r, if c'.castSucc < π c.castSucc then
        Formalism.L2.SG.HidaSetting.hJ ε (f c') (T *ᵥ fam e z' (π c.castSucc)) * Zhat ε (fam e z) (fam e z') G a c'.castSucc else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro c' _
      split_ifs with h1
      · rw [hTc c' _ h1, zero_mul]
      · rfl
    have hL : (∑ c' : Fin r, if c'.castSucc < a then
        conj (Formalism.L2.SG.HidaSetting.hJ ε (f c') (Si *ᵥ fam e z a)) * Zhat ε (fam e z) (fam e z') G c'.castSucc (π c.castSucc) else 0) =
        conj (Formalism.L2.SG.HidaSetting.hJ ε (f c) (Si *ᵥ fam e z a)) * Zhat ε (fam e z) (fam e z') G c.castSucc (π c.castSucc) := by
      rw [Finset.sum_eq_single c]
      · rw [if_pos hca]
      · intro c' _ hc'
        split_ifs
        · have hz : Zhat ε (fam e z) (fam e z') G c'.castSucc (π c.castSucc) = 0 := by
            by_contra hne
            have h2 := (hZ _ _).1 hne
            rw [hπ] at h2
            exact hc' (Fin.castSucc_injective _ h2)
          rw [hz, mul_zero]
        · rfl
      · intro h; exact absurd (Finset.mem_univ c) h
    rw [hL, hR] at h
    have h4 := (mul_eq_zero.1 h).resolve_right ((hZ _ _).2 (hπ _).symm)
    simpa using h4
  refine ⟨fun b => ?_, fun a => ?_⟩
  · rw [flag_expand ε e f z' hfe hfz' T hT b]
    conv_rhs => rw [← add_zero (fam e z' b)]
    congr 1
    apply Finset.sum_eq_zero
    intro c _
    split_ifs with h1
    · rw [hTc c b h1, zero_smul]
    · rw [zero_smul]
  · rw [flag_expand ε e f z hfe hfz Si hSi a]
    conv_rhs => rw [← add_zero (fam e z a)]
    congr 1
    apply Finset.sum_eq_zero
    intro c _
    split_ifs with h1
    · rw [hSc c a h1, zero_smul]
    · rw [zero_smul]
end Formalism.L2.SG.Pf.Carrier.JointQuot
end
end

set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S
open scoped ENNReal ComplexConjugate
open Matrix
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.Carrier Formalism.L2.SG.Pf.Carrier.JointQuot
open Formalism.L2.SG.RealObj
variable {D : D7}
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace Formalism.L2.SG.Pf.Carrier.JointQuot
theorem _root_.solution (X : Formalism.L2.SG.HidaSetting.HidaSetting D) (u u' : D.what₂.Word) (hFx : StVFix X u u') :
    StVKer X u u' := by
  intro w hw v y hy h0
  have hγ : IsPtRep X u u' w (gamW X u u' w) := by
    unfold gamW
    rw [dif_pos hw.1]
    exact hw.1.choose_spec
  have hfe : ∀ a b, Formalism.L2.SG.HidaSetting.hJ (X.B.I.ε v) (Formalism.L2.SG.HidaSetting.rv X.B.I v (X.fR a))
      (Formalism.L2.SG.HidaSetting.rv X.B.I v (X.eR b)) = if b = a then 1 else 0 := by
    intro a b
    change Formalism.L2.SG.HidaSetting.hJ (X.B.I.ε v) (Formalism.L2.SG.HidaSetting.rv X.B.I v (X.crd (X.fY a)))
      (Formalism.L2.SG.HidaSetting.rv X.B.I v (X.crd (X.eX b))) = _
    rw [Formalism.L2.SG.PoincareInHH.Cut.hJ_crd X v (X.fY a) (X.eX b), Formalism.L2.SG.PoincareInHH.Cut.hT_f_e X a b]
    split_ifs <;> simp
  have hfz : ∀ (u₀ : D.what₂.Word) a, Formalism.L2.SG.HidaSetting.hJ (X.B.I.ε v)
      (Formalism.L2.SG.HidaSetting.rv X.B.I v (X.fR a)) (Formalism.L2.SG.HidaSetting.rv X.B.I v (X.zR u₀)) = 0 := by
    intro u₀ a
    change Formalism.L2.SG.HidaSetting.hJ (X.B.I.ε v) (Formalism.L2.SG.HidaSetting.rv X.B.I v (X.crd (X.fY a)))
      (Formalism.L2.SG.HidaSetting.rv X.B.I v (X.crd (X.zu u₀))) = 0
    rw [Formalism.L2.SG.PoincareInHH.Cut.hJ_crd X v (X.fY a) (X.zu u₀), (X.zu_orth u₀ a).2, map_zero]
  have hy' := hy
  obtain ⟨hyN, hyN'⟩ := hy'
  have hSi : Formalism.L2.SG.HidaSetting.InS (fun c => Formalism.L2.SG.HidaSetting.rv X.B.I v (X.eR c))
      (Formalism.L2.SG.HidaSetting.rv X.B.I v (X.zR u)) (uMat y⁻¹) := by
    obtain ⟨h1, _⟩ := nV_inv X u v y hyN
    exact h1
  have hT : Formalism.L2.SG.HidaSetting.InS (fun c => Formalism.L2.SG.HidaSetting.rv X.B.I v (X.eR c))
      (Formalism.L2.SG.HidaSetting.rv X.B.I v (X.zR u')) (uMat ((gamW X u u' w v)⁻¹ * y * gamW X u u' w v)) := by
    obtain ⟨h1, _⟩ := hyN'
    exact h1
  have hrel : uMat y * uMat (gamW X u u' w v) =
      uMat (gamW X u u' w v) * uMat ((gamW X u u' w v)⁻¹ * y * gamW X u u' w v) := by
    rw [← Formalism.L2.SG.PoincareInHH.Cut.uMat_mul, ← Formalism.L2.SG.PoincareInHH.Cut.uMat_mul]
    congr 1
    group
  have hlen : ∀ b : Fin (D.R.rS + 1), b.1 < (w.1.map Prod.snd).sum := fun b => by
    rw [w.2.2]; exact b.2
  let π : Fin (D.R.rS + 1) → Fin (D.R.rS + 1) := fun b =>
    ⟨ptPar w.1 b.1, by have h := ptPar_lt w.1 b.1 (hlen b); rwa [w.2.2] at h⟩
  have hπ : ∀ a, π (π a) = a := fun a => Fin.ext (ptPar_invol w.1 a.1 (hlen a))
  have hZ : ∀ c b, Zhat (X.B.I.ε v) (fam (fun c => Formalism.L2.SG.HidaSetting.rv X.B.I v (X.eR c))
      (Formalism.L2.SG.HidaSetting.rv X.B.I v (X.zR u))) (fam (fun c => Formalism.L2.SG.HidaSetting.rv X.B.I v (X.eR c))
      (Formalism.L2.SG.HidaSetting.rv X.B.I v (X.zR u'))) (uMat (gamW X u u' w v)) c b ≠ 0 ↔ c = π b := by
    intro c b
    have h1 := congrFun (congrFun (hγ v) c) b
    simp only [RealObj.ZhatO, ZX, frm, famSc_one, ptC, Matrix.map_apply, ptMat] at h1
    rw [ptEntry_eq w.1 c.1 b.1 (hlen b)] at h1
    have hsgn : ((-1 : ℂ) ^ (D.R.rS - b.1)) ≠ 0 := pow_ne_zero _ (by norm_num)
    constructor
    · intro hne
      by_contra hcb
      have hv : c.1 ≠ ptPar w.1 b.1 := fun h => hcb (Fin.ext h)
      rw [if_neg hv, map_zero, map_zero] at h1
      exact hne ((mul_eq_zero.1 h1).resolve_left hsgn)
    · intro hcb hz
      have hv : c.1 = ptPar w.1 b.1 := congrArg Fin.val hcb
      rw [if_pos hv, hz, mul_zero] at h1
      exact ptSc_ne w.1 (fun x hx => w.2.1 x hx) b.1 (hlen b) (by simpa using h1.symm)
  have hfree : ∀ (c : Fin D.R.rS) (b : Fin (D.R.rS + 1)), c.castSucc < b →
      π c.castSucc < π b ∨ Formalism.L2.SG.HidaSetting.hJ (X.B.I.ε v) (Formalism.L2.SG.HidaSetting.rv X.B.I v (X.fR c))
        (uMat ((gamW X u u' w v)⁻¹ * y * gamW X u u' w v) *ᵥ
          fam (fun c => Formalism.L2.SG.HidaSetting.rv X.B.I v (X.eR c)) (Formalism.L2.SG.HidaSetting.rv X.B.I v (X.zR u')) b) = 0 := by
    intro c b hcb
    by_cases hbl : blkOf w.1 c.castSucc.1 = blkOf w.1 b.1
    · right
      have hp := congrFun h0 ⟨(c.castSucc, b), hcb, hbl⟩
      simp only [stCoordV, frm, famSc, Matrix.mulVec_smul, hJ_smul_r, Fin.val_castSucc,
        Fin.eta] at hp
      have hrd : (D.host.rdE : ℂ) ≠ 0 := by exact_mod_cast (rdE_pos_c (D := D)).ne'
      rcases mul_eq_zero.1 hp with h | h
      · exact absurd h (pow_ne_zero _ hrd)
      · rcases mul_eq_zero.1 h with h' | h'
        · exact absurd h' (inv_ne_zero (pow_ne_zero _ hrd))
        · exact h'
    · left
      have hle : blkOf w.1 c.castSucc.1 ≤ blkOf w.1 b.1 := blkOf_mono w.1 _ _ (le_of_lt hcb)
      exact ptPar_lt_of_blk w.1 _ _ (hlen _) (hlen _) (lt_of_le_of_ne hle hbl)
  obtain ⟨hTfix, hSfix⟩ := flag_fix_lemma (X.B.I.ε v) (fun c => Formalism.L2.SG.HidaSetting.rv X.B.I v (X.eR c))
    (fun c => Formalism.L2.SG.HidaSetting.rv X.B.I v (X.fR c)) (Formalism.L2.SG.HidaSetting.rv X.B.I v (X.zR u))
    (Formalism.L2.SG.HidaSetting.rv X.B.I v (X.zR u')) hfe (hfz u) (hfz u') (uMat y) (uMat y⁻¹)
    (uMat (gamW X u u' w v)) (uMat ((gamW X u u' w v)⁻¹ * y * gamW X u u' w v)) hSi hT
    (fun x x' => Formalism.L2.SG.RealObj.InfCut.JacobianCoordinates.JL.hJ_adj y x x') hrel π hπ hZ hfree
  have hyy : uMat y * uMat y⁻¹ = 1 := by
    have h := Formalism.L2.SG.PoincareInHH.Cut.uMat_inv_mul y⁻¹
    rwa [inv_inv] at h
  refine hFx w hw v y hy (fun a => ?_) (fun b => ?_)
  · rw [← hSfix a, Matrix.mulVec_mulVec, hyy, Matrix.one_mulVec, hSfix a]
  · rw [Matrix.mulVec_mulVec, hrel, ← Matrix.mulVec_mulVec, hTfix b]
end Formalism.L2.SG.Pf.Carrier.JointQuot
