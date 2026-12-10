-- Prove2me | solution 1 for Formalism.L2.Col.clW_topLaw
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-10T04:47:04.029235+00:00
-- url     : https://prove2.me/submissions/bc40e4c9-9fb6-432d-afc0-30dda1aea4be

import Definitions.hex_11.hex_13.Def_Formalism_LocalToGlobal_Columns_ChainLawPsi
import Definitions.hex_9f.hex_ff.Def_Formalism_LocalToGlobal_Columns_ChainLawXiF
import Definitions.hex_9e.hex_51.Def_Formalism_LocalToGlobal_Columns_ChainTwMain
import Definitions.hex_b1.hex_66.Def_Formalism_LocalToGlobal_Columns_ChainTopLawB
import Definitions.hex_ad.hex_77.Def_Formalism_LocalToGlobal_Columns_RowFormsSym
import Definitions.hex_af.hex_58.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_MemGoodPrimesOfNoExceptional
import Definitions.hex_1a.hex_8e.Def_Formalism_LocalToGlobal_KernelLattices_KerHypAll
import Definitions.hex_40.hex_d2.Def_Formalism_LocalToGlobal_Columns_ChainTwTop
import Definitions.hex_71.hex_25.Def_Formalism_LocalToGlobal_Columns_ChainLawTw
import Theorems.hex_49.hex_42.Thm_Formalism_L2_Col_clW_bridge
import Theorems.hex_53.hex_d9.Thm_Formalism_L2_Col_clW_det_extGH
import Theorems.hex_7a.hex_81.Thm_Formalism_L2_Col_clW_unitV_congr
import Theorems.hex_05.hex_31.Thm_Formalism_L2_Col_clW_lamGBS_lamJsym
import Theorems.hex_da.hex_91.Thm_Formalism_ELL_FormalGroupPointsTorsion_key
import Theorems.hex_02.hex_ee.Thm_Formalism_ELL_FormalGroupQuadraticJets_hb
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_ed.hex_1e.Thm_Formalism_FG_FormalGroupCoefficients_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_ac.hex_e8.Thm_Formalism_L2_Col_SameAt_symm
import Theorems.hex_10.hex_08.Thm_Formalism_L2_Col_ciQ_mem
import Theorems.hex_1a.hex_84.Thm_Formalism_L2_Col_ciQ_notMem_sq
import Theorems.hex_a4.hex_51.Thm_Formalism_L2_Col_clL_base
import Theorems.hex_d2.hex_ab.Thm_Formalism_L2_Col_clL_ext_det
import Theorems.hex_e1.hex_c6.Thm_Formalism_L2_Col_clPf_phiGSLaw
import Theorems.hex_0e.hex_5a.Thm_Formalism_L2_Col_clPsi_restr
import Theorems.hex_58.hex_b4.Thm_Formalism_L2_Col_clX_unitV_inv
import Theorems.hex_eb.hex_eb.Thm_Formalism_L2_Col_clX_unitV_ne
import Theorems.hex_c3.hex_36.Thm_Formalism_L2_Col_ctl_det_red
import Theorems.hex_eb.hex_81.Thm_Formalism_L2_Col_ctl_mem_JGsym
import Theorems.hex_29.hex_f1.Thm_Formalism_L2_Col_r_eq_sym
import Theorems.hex_20.hex_8f.Thm_Formalism_L2_Col_ranks_frame_inequalities
import Theorems.hex_46.hex_2c.Thm_Formalism_L2_Col_t_pos
import Theorems.hex_c3.hex_74.Thm_Formalism_L2_DIV_IsAbsIrrChar_map_inv
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_3b.hex_41.Thm_Formalism_L2_Ker_Cong1_symm
import Theorems.hex_d2.hex_fd.Thm_Formalism_L2_Ker_intAt_det
import Theorems.hex_32.hex_b7.Thm_Formalism_L2_Ker_intAt_det_inv
import Theorems.hex_7a.hex_a4.Thm_Formalism_L2_Ker_isUnit_reduction_of_integralAt_inv
import Theorems.hex_08.hex_70.Thm_Formalism_L2_Ker_unitV_inv
import Theorems.hex_8b.hex_3b.Thm_Formalism_L2_Th1_A_IsDer_toDerivation_apply
import Theorems.hex_bc.hex_a9.Thm_Formalism_L2_Th1_A_Plus_map_inv
import Theorems.hex_d6.hex_24.Thm_Formalism_L2_Th1_A_dLDR_apply
import Theorems.hex_34.hex_e9.Thm_Formalism_L2_Th1_A_dLD_apply
import Theorems.hex_94.hex_ac.Thm_Formalism_L2_Th1_B_Jets_key
import Theorems.hex_75.hex_55.Thm_Formalism_L2_Th1_B_Ph_hs
import Theorems.hex_23.hex_e8.Thm_Formalism_L2_Th1_C_Clo_CoeffCont_subst
import Theorems.hex_48.hex_e5.Thm_Formalism_L2_Th1_F_LegendreModelEllipticTorsion_key
import Theorems.hex_dc.hex_65.Thm_Formalism_L2_Th1_H_IsQuadFn0_symm
import Theorems.hex_07.hex_ef.Thm_Formalism_L2_Th1_H_IsQuadFn_symm
import Theorems.hex_86.hex_18.Thm_Formalism_LT_InvIntP_key
import Theorems.hex_aa.hex_b7.Thm_Formalism_MainNotions_GL3Columns_IsRatU_inv
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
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
import Theorems.hex_55.hex_bd.Thm_UpperTheory_MUQ_mu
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
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.Frame.iso_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
attribute [local simp] Formalism.L2.Th1.A.IsDer.toDerivation_apply
attribute [local simp] Formalism.L2.Th1.A.dLDR_apply
attribute [local simp] Formalism.L2.Th1.A.dLD_apply
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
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



set_option autoImplicit false
open NumberField IsDedekindDomain Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Ker
variable {X : Fields} {Pr : Primes X} {R : Ranks} {Ch : Chars X Pr R.m}
  {sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)} {S : Set ℕ} {mu : Tup X.F X.E X.K S}
  {cst : LocCst X (rowSG Pr sel mu)} {L : ChIdx X Pr R (QE sel (mu : Chr X.F X.E X.K))} {G : ChGlob X R.m} {m2 : ℕ}
namespace Formalism.L2.Col
theorem _root_.solution (hok : L.Ok Ch sel mu cst G m2) (hX : X.Ok) (hPr : Pr.Ok) (hCh : Ch.Ok) (hs : cst.sharp = true)
    (b : L.β (m2 + 1)) (hb : ∀ P : rowSG Pr sel mu, P.1 ∈ Pr.vGs → L.h (m2 + 1) b P = 1) :
    TopLaw Ch sel mu cst L (rPsymF Ch) m2 b := by
  intro w hw h h₁ hh₁ κ κr κt hκ hκr hκt y
  classical
  obtain ⟨σ₀⟩ : Nonempty (X.K →+* ℂ) := inferInstance
  have hB := clL_base hok hX hPr hCh hs
  have hm := hB.hm
  have hq := ciQ_mem w.1
  have hu := ciQ_notMem_sq hX hPr hw
  have ht := t_pos R
  have hrr := r_eq_sym R
  have hX' := rank_X'_eq R
  obtain ⟨hk1, hr1, hN1, -⟩ := ranks_frame_inequalities R hm (j := m2 + 1) le_rfl

  obtain ⟨hJ, hlam⟩ := clW_bridge hok hX hPr hCh hs (j := m2 + 1) le_rfl b ⟨w.1, hw⟩ (hb w hw) h⁻¹ κ.1 κ.2
    (fun x hx => by rw [hκ x hx]; rfl)

  have hH : h₁ w ∈ HJsym (𝓞 X.E ⧸ w.1.asIdeal) (R.N R.m - 1) R.k R.r R.t R.m R.rS (r_le_X' R) := by
    have h2 := hh₁
    change h₁ w ∈ ((rowTyG Ch (rPsymF Ch)).glue (rowTyQ R (mu : Chr X.F X.E X.K) (QE sel (mu : Chr X.F X.E X.K))) w).H at h2
    rw [LevFam.glue_of_mem _ _ w hw] at h2
    exact h2
  have hκrs : κr.1.symm ∈ GLint X.E (R.N R.m - 1) w.1 := (GLint X.E (R.N R.m - 1) w.1).inv_mem κr.2
  have hredr : ∀ x ∈ stdAt X.E (R.N R.m - 1) w.1, redV w.1 (κr.1.symm x) = (h₁ w).1.mulVec (redV w.1 x) := by
    intro x hx
    have hy : κr.1.symm x ∈ stdAt X.E (R.N R.m - 1) w.1 := (hκrs x).2 hx
    have e := hκr _ hy
    rw [LinearEquiv.apply_symm_apply] at e
    rw [e, Matrix.mulVec_mulVec]
    have hm1 : ((h₁ w).1 : Matrix (Fin (R.N R.m - 1)) (Fin (R.N R.m - 1)) (𝓞 X.E ⧸ w.1.asIdeal)) * ((h₁ w)⁻¹).1 = 1 := by
      rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
    rw [hm1, Matrix.one_mulVec]
  have hγ : κr.1.symm ∈ LocE.JGsym w.1 (qOf w.1) R.k R.rS R.r R.t (R.N R.m - 1) 0 :=
    ctl_mem_JGsym hq hu hr1 (by omega) (r_le_X' R) ht (by omega) hκrs hH hredr
  have e1 : psi0P Ch w.1 = Ch.psi0 ⟨w.1, hw⟩ := by
    unfold psi0P
    rw [dif_pos hw]
  have e2 : chiP Ch w.1 = chiAt Ch ⟨w.1, hw⟩ := by
    unfold chiP
    rw [dif_pos hw]
  have hlamT : LocE.lamGBS (qOf w.1) (psi0P Ch w.1) (chiP Ch w.1) R.k R.r R.t R.m (R.N R.m - 1) 0 κr.1.symm.toLinearMap =
      ((lamJsym (Ch.psi0 ⟨w.1, hw⟩) (chiAt Ch ⟨w.1, hw⟩) (R.N R.m - 1) R.k R.r R.t R.m R.rS (r_le_X' R) ⟨h₁ w, hH⟩ : X.Kˣ) : X.K) := by
    rw [e1, e2]
    exact clW_lamGBS_lamJsym σ₀ _ _ hrr ht (by omega) (r_le_X' R) (by omega) ⟨h₁ w, hH⟩ κr.1.symm hκrs hredr
  have hlamR : ((((rowTy Ch sel mu (rPsymF Ch)).inv w).lam ⟨h₁ w, hh₁⟩)⁻¹ : X.Kˣ) =
      lamJsym (Ch.psi0 ⟨w.1, hw⟩) (chiAt Ch ⟨w.1, hw⟩) (R.N R.m - 1) R.k R.r R.t R.m R.rS (r_le_X' R) ⟨h₁ w, hH⟩ := by
    have key : ∀ (l : Lev (𝓞 X.E ⧸ w.1.asIdeal) X.K (R.N R.m - 1)), l = rowTy Ch sel mu (rPsymF Ch) w →
        ∀ (M : ↥l.H) (hM : M.1 ∈ HJsym (𝓞 X.E ⧸ w.1.asIdeal) (R.N R.m - 1) R.k R.r R.t R.m R.rS (r_le_X' R)),
          (l.inv.lam M)⁻¹ = lamJsym (Ch.psi0 ⟨w.1, hw⟩) (chiAt Ch ⟨w.1, hw⟩) (R.N R.m - 1) R.k R.r R.t R.m R.rS (r_le_X' R) ⟨M.1, hM⟩ := by
      intro l hl M hM
      have hl' : l = rowTyG Ch (rPsymF Ch) ⟨w.1, hw⟩ := by
        rw [hl]
        exact LevFam.glue_of_mem _ _ w hw
      subst hl'
      show ((lamJsym _ _ _ _ _ _ _ _ _ M)⁻¹)⁻¹ = _
      rw [inv_inv]
      rfl
    exact key _ rfl ⟨h₁ w, hh₁⟩ hH
  have hPhi : PhiTop Ch mu cst.sharp m2 w.1 = LocE.PhiGS (qOf w.1) (psi0P Ch w.1) (chiP Ch w.1) R.k R.rS R.r R.t R.m
      (cOf R (m2 + 1)) (R.N (m2 + 1)) 0 (R.N R.m - 1) := by
    unfold PhiTop
    rw [if_pos hw, hs, if_pos rfl]
  have harg : κr.1.symm.toLinearMap ∘ₗ y ∘ₗ κ.1.toLinearMap ∘ₗ LinearMap.funLeft X.E X.E (Fin.castAdd (cOf R (m2 + 1))) =
      κr.1.symm.toLinearMap ∘ₗ (y ∘ₗ LinearMap.funLeft X.E X.E (Fin.castAdd (cOf R (m2 + 1)))) ∘ₗ
        (clL_ext (cOf R (m2 + 1)) κ.1).toLinearMap := by
    apply LinearMap.ext
    intro v
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
    rw [clPsi_restr]
  have hyp : PhiGSLawHyp w.1 (qOf w.1) R.k R.rS R.r R.t R.m (cOf R (m2 + 1)) (R.N (m2 + 1)) 0 (R.N R.m - 1) :=
    ⟨hq, hu, by omega, hk1, by omega, hr1, ht, by rw [show R.m - 1 = m2 + 1 by omega]; exact hN1.symm, by omega⟩
  have hlaw := clPf_phiGSLaw hyp (psi0P Ch w.1) (chiP Ch w.1) _ hγ _ hJ (y ∘ₗ LinearMap.funLeft X.E X.E (Fin.castAdd (cOf R (m2 + 1))))
  rw [show R.m - 1 = m2 + 1 by omega] at hlaw

  have hd := intAt_det κ.1 κ.2
  have hd' := intAt_det_inv κ.1 κ.2
  have hd0 : ((LinearEquiv.det κ.1 : X.Eˣ) : X.E) ≠ 0 := Units.ne_zero _
  have he := intAt_det κr.1 κr.2
  have he' := intAt_det_inv κr.1 κr.2
  have he0 : ((LinearEquiv.det κr.1 : X.Eˣ) : X.E) ≠ 0 := Units.ne_zero _
  have hu1 := clX_unitV_ne (chiP Ch w.1 (m2 + 1)) (isUnit_reduction_of_integralAt_inv hd hd' hd0)
  have hu2 := clX_unitV_ne (chiP Ch w.1 (m2 + 1)) (isUnit_reduction_of_integralAt_inv he he' he0)
  have hsymm : ((LinearEquiv.det κr.1.symm : X.Eˣ) : X.E) = ((LinearEquiv.det κr.1 : X.Eˣ) : X.E)⁻¹ := by
    rw [LinearEquiv.det_symm]
    try rw [map_inv]
    rw [Units.val_inv_eq_inv_val]
  have hdt : LocE.unitV (chiP Ch w.1 (m2 + 1)) ((LinearEquiv.det κt.1 : X.Eˣ) : X.E) =
      LocE.unitV (chiP Ch w.1 (m2 + 1)) ((LinearEquiv.det κr.1 : X.Eˣ) : X.E) := by
    apply clW_unitV_congr
    rw [(ctl_det_red κt.2 hκt).2, (ctl_det_red κr.2 hκr).2]
    rw [show (extGH (N_m_succ R) h₁ w)⁻¹ = extGH (N_m_succ R) h₁⁻¹ w by rw [map_inv]; rfl, clW_det_extGH]
    rfl
  have hS : rhoS Ch sel mu (m2 + 1) w ((LinearEquiv.det κ.1 : X.Eˣ) : X.E) =
      LocE.unitV (chiP Ch w.1 (m2 + 1)) ((LinearEquiv.det κ.1 : X.Eˣ) : X.E) := by
    unfold rhoS
    rw [if_pos hw]
  have hT : rhoT Ch sel mu (m2 + 1) w ((LinearEquiv.det κt.1 : X.Eˣ) : X.E) =
      (LocE.unitV (chiP Ch w.1 (m2 + 1)) ((LinearEquiv.det κt.1 : X.Eˣ) : X.E))⁻¹ := by
    unfold rhoT
    rw [if_pos hw, unitV_inv]
  rw [hPhi, harg, hlaw, hlamT, hlam, hS, hT, hdt, clL_ext_det, hsymm, clX_unitV_inv _ he he' he0, hlamR, map_inv,
    Units.val_inv_eq_inv_val]
  field_simp
end Formalism.L2.Col
