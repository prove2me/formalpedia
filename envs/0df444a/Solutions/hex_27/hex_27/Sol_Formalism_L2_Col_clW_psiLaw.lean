-- Prove2me | solution 1 for Formalism.L2.Col.clW_psiLaw
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-09T20:37:51.160356+00:00
-- url     : https://prove2.me/submissions/5c39fd6a-37ba-48ba-b6e0-227b7496a5dd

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
import Theorems.hex_02.hex_ee.Thm_Formalism_ELL_FormalGroupQuadraticJets_hb
import Theorems.hex_42.hex_29.Thm_Formalism_ELL_FormalGroupQuadraticJets_hv
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_ac.hex_e8.Thm_Formalism_L2_Col_SameAt_symm
import Theorems.hex_d2.hex_ab.Thm_Formalism_L2_Col_clL_ext_det
import Theorems.hex_b9.hex_1a.Thm_Formalism_L2_Col_clPsi_joinCol
import Theorems.hex_58.hex_b4.Thm_Formalism_L2_Col_clX_unitV_inv
import Theorems.hex_eb.hex_eb.Thm_Formalism_L2_Col_clX_unitV_ne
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
import Theorems.hex_75.hex_55.Thm_Formalism_L2_Th1_B_Ph_hs
import Theorems.hex_dc.hex_65.Thm_Formalism_L2_Th1_H_IsQuadFn0_symm
import Theorems.hex_07.hex_ef.Thm_Formalism_L2_Th1_H_IsQuadFn_symm
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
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
    (hone : ∀ j, j ≤ m2 + 1 → ∀ (b : L.β j) (P : rowSG Pr sel mu), P.1 ∈ Pr.vGs → L.h j b P = 1)
    (hΦ : ∀ P ∈ Pr.vGs, PhiGSLaw P (qOf P) (psi0P Ch P) (chiP Ch P) R.k R.rS R.r R.t (m2 + 1) (cOf R m2) (R.N m2) (cOf R (m2 + 1)) (R.N (m2 + 1)))
    (al : L.β m2) (b : L.β (m2 + 1)) : PsiLaw Ch sel mu cst L m2 al b := by
  intro P hP h₀ h κ₀ κ hκ₀ hκ x₀ y'
  have hal := hone m2 (by omega) al P hP
  have hb := hone (m2 + 1) le_rfl b P hP
  obtain ⟨hJ₀, hlam₀⟩ := clW_bridge hok hX hPr hCh hs (j := m2) (by omega) al ⟨P.1, hP⟩ hal h₀⁻¹ κ₀.1 κ₀.2
    (fun x hx => by rw [hκ₀ x hx]; rfl)
  have hκs : κ.1.symm ∈ GLint X.E (R.N (m2 + 1)) P.1 := (GLint X.E (R.N (m2 + 1)) P.1).inv_mem κ.2
  obtain ⟨hJ, hlam⟩ := clW_bridge hok hX hPr hCh hs (j := m2 + 1) le_rfl b ⟨P.1, hP⟩ hb h κ.1.symm hκs
    (fun x hx => by
      have hy : κ.1.symm x ∈ stdAt X.E (R.N (m2 + 1)) P.1 := (hκs x).2 hx
      have e := hκ _ hy
      rw [LinearEquiv.apply_symm_apply] at e
      rw [e, Matrix.mulVec_mulVec]
      have hm1 : (h.1.1 : Matrix (Fin (R.N (m2 + 1))) (Fin (R.N (m2 + 1))) (𝓞 X.E ⧸ P.1.asIdeal)) * (h.1⁻¹).1 = 1 := by
        rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
      rw [hm1, Matrix.one_mulVec])

  have hPsi : ∀ (z₀ : HomE X.E (R.N m2) (R.N (m2 + 1))) (z : Sp X.E (R.N (m2 + 1))),
      PsiAt Ch sel mu cst m2 P (L.h m2 al P) z₀ z =
        (muAt Ch sel mu cst m2 P ((LinearEquiv.det (1 : AutY X R m2) : X.Eˣ) : X.E) *
            (muAt Ch sel mu cst m2 P ((LinearEquiv.det (1 : AutY X R (m2 + 1)) : X.Eˣ) : X.E))⁻¹ *
            cst.sq P ^ (-(LocE.vP P.1 (qOf P.1) ((LinearEquiv.det (1 : AutY X R m2) : X.Eˣ) : X.E)) * (R.N (m2 + 1) + cOf R (m2 + 1))) *
            cst.sq P ^ (LocE.vP P.1 (qOf P.1) ((LinearEquiv.det (1 : AutY X R (m2 + 1)) : X.Eˣ) : X.E) * (R.N m2 + cOf R m2))) *
          LocE.PhiGS (qOf P.1) (psi0P Ch P.1) (chiP Ch P.1) R.k R.rS R.r R.t (m2 + 1) (cOf R m2) (R.N m2) (cOf R (m2 + 1)) (R.N (m2 + 1))
            (joinCol z₀ z) := by
    intro z₀ z
    rw [hal]
    unfold PsiAt omPhi Loc.om PhiAt
    rw [if_pos hP, hs, if_pos rfl]
    rfl
  rw [hPsi, hPsi, clPsi_joinCol, hΦ P.1 hP _ hJ _ hJ₀]
  simp only [Nat.add_sub_cancel]
  try simp only [Subtype.coe_mk] at hlam hlam₀
  rw [hlam, hlam₀]
  have he := intAt_det κ.1 κ.2
  have he' := intAt_det_inv κ.1 κ.2
  have he0 : ((LinearEquiv.det κ.1 : X.Eˣ) : X.E) ≠ 0 := Units.ne_zero _
  have hd := intAt_det κ₀.1 κ₀.2
  have hd' := intAt_det_inv κ₀.1 κ₀.2
  have hd0 : ((LinearEquiv.det κ₀.1 : X.Eˣ) : X.E) ≠ 0 := Units.ne_zero _
  have hu := clX_unitV_ne (chiP Ch P.1 m2) (isUnit_reduction_of_integralAt_inv hd hd' hd0)
  have hv := clX_unitV_ne (chiP Ch P.1 m2) (isUnit_reduction_of_integralAt_inv he he' he0)
  have hsymm : ((LinearEquiv.det κ.1.symm : X.Eˣ) : X.E) = ((LinearEquiv.det κ.1 : X.Eˣ) : X.E)⁻¹ := by
    rw [LinearEquiv.det_symm]
    try rw [map_inv]
    rw [Units.val_inv_eq_inv_val]
  have hS : rhoS Ch sel mu m2 P ((LinearEquiv.det κ₀.1 : X.Eˣ) : X.E) = LocE.unitV (chiP Ch P.1 m2) ((LinearEquiv.det κ₀.1 : X.Eˣ) : X.E) := by
    unfold rhoS
    rw [if_pos hP]
  have hT : rhoT Ch sel mu m2 P ((LinearEquiv.det κ.1 : X.Eˣ) : X.E) =
      (LocE.unitV (chiP Ch P.1 m2) ((LinearEquiv.det κ.1 : X.Eˣ) : X.E))⁻¹ := by
    unfold rhoT
    rw [if_pos hP, unitV_inv]
  rw [hS, hT, clL_ext_det, clL_ext_det, hsymm, clX_unitV_inv _ he he' he0, map_inv, Units.val_inv_eq_inv_val]
  field_simp
end Formalism.L2.Col
