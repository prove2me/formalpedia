-- Prove2me | solution 1 for Formalism.L2.KerInert.MModelS.modelTieS_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T14:52:20.399481+00:00
-- url     : https://prove2.me/submissions/d3293485-666a-4161-8dba-316087984225

import Definitions.hex_a8.hex_5a.Def_Formalism_LocalToGlobal_InertKernelTheory_OneCopyTh1S
import Definitions.hex_b3.hex_2c.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_MMModel
import Definitions.hex_b4.hex_e8.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_SigmaAlg
import Definitions.hex_02.hex_78.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_AnalyticIdentityTheorems_LatticeOnly
import Definitions.hex_0a.hex_05.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_MMModelS
import Theorems.hex_3f.hex_82.Thm_Formalism_L2_KerInert_MModelS_uinv_mul_scale
import Theorems.hex_4b.hex_54.Thm_Formalism_L2_KerInert_MModelS_ePartS
import Theorems.hex_f2.hex_fe.Thm_Formalism_L2_KerInert_MModelS_g2_eq_pow_four_mul_g2_scalePair
import Theorems.hex_4d.hex_ae.Thm_Formalism_L2_KerInert_MModelS_g3_eq_pow_six_mul_g3_scalePair
import Theorems.hex_3d.hex_b8.Thm_Formalism_L2_KerInert_MModelS_s2_eq_sq_mul_s2_scalePair
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_96.hex_4c.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_B5_g2_g3_eq_periodPair
import Theorems.hex_b6.hex_d6.Thm_Formalism_L2_KerInert_Dict_formal_logarithm_agree
import Theorems.hex_42.hex_28.Thm_Formalism_L2_KerInert_MModel_X_mul_shift
import Theorems.hex_07.hex_04.Thm_Formalism_L2_KerInert_MModel_param
import Theorems.hex_dc.hex_f3.Thm_Formalism_L2_KerInert_MModel_scaleVC_smul
import Theorems.hex_2f.hex_ae.Thm_Formalism_L2_KerInert_MModel_sig_at
import Theorems.hex_88.hex_ae.Thm_Formalism_L2_KerInert_ModelP_X_mul_shift
import Theorems.hex_a7.hex_63.Thm_Formalism_L2_KerInert_ModelP_vc_gen
import Theorems.hex_cb.hex_3e.Thm_Formalism_L2_KerInert_Sigma_lamC_coe
import Theorems.hex_44.hex_d2.Thm_Formalism_L2_KerInert_Sigma_sgSer_eq
import Theorems.hex_62.hex_a1.Thm_Formalism_L2_Th1_A_IsDer_map_mul
import Theorems.hex_f2.hex_62.Thm_Formalism_L2_Th1_A_IsDer_map_neg
import Theorems.hex_11.hex_fe.Thm_Formalism_L2_Th1_A_IsDer_map_ofNat
import Theorems.hex_6d.hex_02.Thm_Formalism_L2_Th1_A_IsDer_map_pow
import Theorems.hex_8b.hex_3b.Thm_Formalism_L2_Th1_A_IsDer_toDerivation_apply
import Theorems.hex_d6.hex_24.Thm_Formalism_L2_Th1_A_dLDR_apply
import Theorems.hex_34.hex_e9.Thm_Formalism_L2_Th1_A_dLD_apply
import Theorems.hex_0e.hex_7c.Thm_Formalism_L2_Th1_A_shortInv
import Theorems.hex_75.hex_55.Thm_Formalism_L2_Th1_B_Ph_hs
import Theorems.hex_23.hex_e8.Thm_Formalism_L2_Th1_C_Clo_CoeffCont_subst
import Theorems.hex_0a.hex_35.Thm_Formalism_L2_Th1_D_FAux_cc_phFF
import Theorems.hex_df.hex_c7.Thm_Formalism_L2_Th1_D_FAux_thetaS_map
import Theorems.hex_d9.hex_de.Thm_Formalism_L2_Th1_E_Joints_map_phFF
import Theorems.hex_f3.hex_36.Thm_Formalism_L2_Th1_E_TransW_Sim_symm
import Theorems.hex_49.hex_3d.Thm_Formalism_L2_Th1_E_TransW_Sim_trans
import Theorems.hex_a5.hex_09.Thm_Formalism_L2_Th1_F_EndoZ_T_congr
import Theorems.hex_fc.hex_9e.Thm_Formalism_L2_Th1_F_Universal_IsU_congr
import Theorems.hex_dc.hex_65.Thm_Formalism_L2_Th1_H_IsQuadFn0_symm
import Theorems.hex_07.hex_ef.Thm_Formalism_L2_Th1_H_IsQuadFn_symm
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_67.hex_1d.Thm_Formalism_MainNotions_ShortIntervalPrimes_zero_ne_one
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
import Theorems.hex_fc.hex_e3.Thm_ReciprocityTheory_ChartRestriction_L1_Cg_symm
import Theorems.hex_24.hex_e0.Thm_ReciprocityTheory_ChartRestriction_L1_Cg_trans
import Theorems.hex_ab.hex_b1.Thm_ReciprocityTheory_Coh_Cx_Hom_H_cls
import Theorems.hex_2d.hex_67.Thm_ReciprocityTheory_Coh_Cx_Hom_Z_apply
import Theorems.hex_3d.hex_fa.Thm_ReciprocityTheory_Coh_Cx_Hom_comp_f
import Theorems.hex_48.hex_80.Thm_ReciprocityTheory_Coh_Cx_Hom_id_H
import Theorems.hex_04.hex_b3.Thm_ReciprocityTheory_Coh_Cx_Hom_id_f
import Theorems.hex_01.hex_47.Thm_ReciprocityTheory_Coh_Cx_cls_add
import Theorems.hex_28.hex_14.Thm_ReciprocityTheory_Coh_Cx_cls_d
import Theorems.hex_e0.hex_0a.Thm_ReciprocityTheory_Coh_Cx_cls_eq_zero_iff
import Theorems.hex_a3.hex_f8.Thm_ReciprocityTheory_Coh_Cx_cls_neg
import Theorems.hex_e5.hex_0b.Thm_ReciprocityTheory_Coh_Cx_cls_smul
import Theorems.hex_5c.hex_d8.Thm_ReciprocityTheory_Coh_Cx_cls_sub
import Theorems.hex_72.hex_c2.Thm_ReciprocityTheory_Coh_Cx_cls_zero
import Theorems.hex_dc.hex_81.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_Herbrand_Tmap_mk
import Theorems.hex_e9.hex_b3.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_Herbrand_dHom_apply
import Theorems.hex_b1.hex_29.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_Herbrand_kerMap_coe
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
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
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
attribute [local simp] ReciprocityTheory.Coh.Cx.Hom.H_cls
attribute [local simp] ReciprocityTheory.Coh.Cx.Hom.Z_apply
attribute [local simp] ReciprocityTheory.Coh.Cx.Hom.comp_f
attribute [local simp] ReciprocityTheory.Coh.Cx.Hom.id_H
attribute [local simp] ReciprocityTheory.Coh.Cx.Hom.id_f
attribute [local simp] ReciprocityTheory.Coh.Cx.cls_add
attribute [local simp] ReciprocityTheory.Coh.Cx.cls_d
attribute [local simp] ReciprocityTheory.Coh.Cx.cls_eq_zero_iff
attribute [local simp] ReciprocityTheory.Coh.Cx.cls_neg
attribute [local simp] ReciprocityTheory.Coh.Cx.cls_smul
attribute [local simp] ReciprocityTheory.Coh.Cx.cls_sub
attribute [local simp] ReciprocityTheory.Coh.Cx.cls_zero
attribute [local simp] ReciprocityTheory.DiscreteGroups.LocalClassField.Herbrand.Tmap_mk
attribute [local simp] ReciprocityTheory.DiscreteGroups.LocalClassField.Herbrand.dHom_apply
attribute [local simp] ReciprocityTheory.DiscreteGroups.LocalClassField.Herbrand.kerMap_coe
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
open Formalism Formalism.L2 Formalism.L2.KerInert Formalism.L2.KerInert.MModelS
open PowerSeries
open Formalism.L2.Th1.A (shortW logSer expSer wpReg)
open Formalism.L2.KerInert.MModel (scaleVC scaleVC_smul param sig_at X_mul_shift)
variable {p : ℕ} [Fact p.Prime]
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric Formalism.L2.Ker
open Formalism.L2.Th1.CM (MaximalUnramifiedExtension)
namespace Formalism.L2.KerInert.MModelS
theorem _root_.solution (hInv : Formalism.L2.KerInert.Sigma.InvAlg) (hS2 : Formalism.L2.KerInert.Sigma.SecondEisensteinAlgebraic) :
    Formalism.L2.KerInert.ModelTieS := by
  intro D cc δ B hcc hδ p _ h5 hin lam ι hι c hc g2 g3 ε s2 hLT n2 n3 nd hε hS C wq hCm hwq
  have hp2 : 2 ≤ p := by omega
  set L := B.L with hLdef
  have hlat : L.lattice.toAddSubgroup = lamOf D cc δ := B.lat
  have hΛ : B.tor.abelian₂ = lamOf D cc δ := rfl
  obtain ⟨hg2, hg3⟩ := hInv D cc δ hcc hδ L hlat
  have hs := hS2 D cc δ hcc hδ L hlat
  set a2 : Qbar := ⟨L.g₂, hg2⟩ with ha2
  set a3 : Qbar := ⟨L.g₃, hg3⟩ with ha3
  set s0 : Qbar := ⟨Formalism.L2.Th1.F.s2 L, hs⟩ with hs0
  obtain ⟨e2, e3⟩ := Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.B5.g2_g3_eq_periodPair (lamOf D cc δ) L
    (congrArg (fun A : AddSubgroup ℂ => (A : Set ℂ)) hlat)
  set a : ℂ_[p] := ι c with hadef
  have ha0 : a ≠ 0 := (map_ne_zero ι).2 hc
  set ε' : ℂ_[p] := a * (ε : ℂ_[p]) with hε'
  have j2 : ι L.g₂ = ε' ^ 4 * (g2 : ℂ_[p]) := by
    rw [g2_eq_pow_four_mul_g2_scalePair L c hc, map_mul, map_pow, hLT.1, hε']; ring
  have j3 : ι L.g₃ = ε' ^ 6 * (g3 : ℂ_[p]) := by
    rw [g3_eq_pow_six_mul_g3_scalePair L c hc, map_mul, map_pow, hLT.2.1, hε']; ring
  have js : ι (Formalism.L2.Th1.F.s2 L) = ε' ^ 2 * (s2 : ℂ_[p]) := by
    rw [s2_eq_sq_mul_s2_scalePair L c hc, map_mul, map_pow, hLT.2.2, hε']; ring
  have l2 : lam a2 = ε' ^ 4 * (g2 : ℂ_[p]) := (hι a2).symm.trans j2
  have l3 : lam a3 = ε' ^ 6 * (g3 : ℂ_[p]) := (hι a3).symm.trans j3
  have ls : lam s0 = ε' ^ 2 * (s2 : ℂ_[p]) := (hι s0).symm.trans js

  have hW0 : wModel lam B.tor.abelian₂ = Formalism.L2.Th1.A.shortW (ε' ^ 4 * (g2 : ℂ_[p])) (ε' ^ 6 * (g3 : ℂ_[p])) := by
    have e4 : lamC lam (-(Formalism.MainNotions.TaylorLogMetric.g2 (lamOf D cc δ)) / 4) = -(lam a2) / 4 := by
      have : -(Formalism.MainNotions.TaylorLogMetric.g2 (lamOf D cc δ)) / 4 = ((-a2 / 4 : Qbar) : ℂ) := by rw [e2]; push_cast; rfl
      rw [this, Formalism.L2.KerInert.Sigma.lamC_coe, map_div₀, map_neg, map_ofNat]
    have e6 : lamC lam (-(Formalism.MainNotions.TaylorLogMetric.g3 (lamOf D cc δ)) / 4) = -(lam a3) / 4 := by
      have : -(Formalism.MainNotions.TaylorLogMetric.g3 (lamOf D cc δ)) / 4 = ((-a3 / 4 : Qbar) : ℂ) := by rw [e3]; push_cast; rfl
      rw [this, Formalism.L2.KerInert.Sigma.lamC_coe, map_div₀, map_neg, map_ofNat]
    rw [hΛ]
    ext
    · rfl
    · rfl
    · rfl
    · show lamC lam (-(Formalism.MainNotions.TaylorLogMetric.g2 (lamOf D cc δ)) / 4) = -(ε' ^ 4 * (g2 : ℂ_[p])) / 4
      rw [e4, l2]
    · show lamC lam (-(Formalism.MainNotions.TaylorLogMetric.g3 (lamOf D cc δ)) / 4) = -(ε' ^ 6 * (g3 : ℂ_[p])) / 4
      rw [e6, l3]
  have hsg : sgSer lam B.tor.abelian₂ = Formalism.L2.Th1.B.sgStar ((a * (ε : ℂ_[p])) ^ 2 * (s2 : ℂ_[p]))
      (Formalism.L2.Th1.F.pOf ((a * (ε : ℂ_[p])) ^ 4 * (g2 : ℂ_[p])) ((a * (ε : ℂ_[p])) ^ 6 * (g3 : ℂ_[p]))) := by
    rw [hΛ, ← hlat, Formalism.L2.KerInert.Sigma.sgSer_eq lam L a2 a3 s0 rfl rfl rfl, l2, l3, ls]

  set ua : ℂ_[p]ˣ := Units.mk0 a ha0 with hua
  set C₂ := C * scaleVC ua with hC₂
  have hW2 : C₂ • Formalism.L2.Th1.A.shortW ((ε : ℂ_[p]) ^ 4 * (g2 : ℂ_[p])) ((ε : ℂ_[p]) ^ 6 * (g3 : ℂ_[p])) =
      C • wModel lam B.tor.abelian₂ := by
    rw [hC₂, mul_smul, scaleVC_smul, hW0, hε', hua, Units.val_mk0]
    congr 2 <;> ring
  obtain ⟨i1, i2, i3, -, -, hΔ1⟩ := hCm
  have hΔ : ‖(C • wModel lam B.tor.abelian₂).Δ‖ = 1 := by rw [hΔ1, norm_one]
  rw [← hW2] at i1 i2 i3 hΔ
  have hth : ∀ n, ‖PowerSeries.coeff n (Formalism.L2.Th1.D.thetaS p (g2 : ℂ_[p]) (g3 : ℂ_[p]) (ε : ℂ_[p]))‖ ≤ 1 := by
    intro n
    have hm := Formalism.L2.Th1.D.FAux.thetaS_map (MaximalUnramifiedExtension p).subtype hp2 g2 g3 ε
    have e : PowerSeries.coeff n (Formalism.L2.Th1.D.thetaS p (g2 : ℂ_[p]) (g3 : ℂ_[p]) (ε : ℂ_[p])) =
        (MaximalUnramifiedExtension p).subtype (PowerSeries.coeff n (Formalism.L2.Th1.D.thetaS p g2 g3 ε)) := by
      rw [← PowerSeries.coeff_map, hm]; rfl
    rw [e]
    exact hS n
  obtain ⟨h, hh0, hhI, hh1, hlog⟩ := param h5 (g2 : ℂ_[p]) (g3 : ℂ_[p]) (ε : ℂ_[p]) hε n2 n3 nd hth C₂ i1 i2 i3 hΔ
  have hSΔ : ‖(Formalism.L2.Th1.A.shortW ((ε : ℂ_[p]) ^ 4 * (g2 : ℂ_[p])) ((ε : ℂ_[p]) ^ 6 * (g3 : ℂ_[p]))).Δ‖ = 1 := by
    rw [(Formalism.L2.Th1.A.shortInv ℂ_[p] _ _).2.2.2]
    have : ((ε : ℂ_[p]) ^ 4 * (g2 : ℂ_[p])) ^ 3 - 27 * ((ε : ℂ_[p]) ^ 6 * (g3 : ℂ_[p])) ^ 2 =
        (ε : ℂ_[p]) ^ 12 * ((g2 : ℂ_[p]) ^ 3 - 27 * (g3 : ℂ_[p]) ^ 2) := by ring
    rw [this, norm_mul, norm_pow, show ‖(ε : ℂ_[p])‖ = 1 from hε, one_pow, one_mul]
    exact nd
  obtain ⟨hu1, -, -, -, -⟩ := Formalism.L2.KerInert.ModelP.vc_gen h5 _ (by simp [Formalism.L2.Th1.A.shortW])
    (by simp [Formalism.L2.Th1.A.shortW]) (by simp [Formalism.L2.Th1.A.shortW]) hSΔ C₂ i1 i2 i3 hΔ
  have hu2 := uinv_mul_scale C ua
  rw [← hC₂, hua, Units.val_mk0] at hu2
  have hunit : ‖((C.u⁻¹ : ℂ_[p]ˣ) : ℂ_[p]) * a‖ = 1 := by
    rw [← hu2, Units.val_inv_eq_inv_val, norm_inv, hu1, inv_one]
  have hfl : flog (C • wModel lam B.tor.abelian₂) wq = Formalism.L2.Th1.A.logSer (C • wModel lam B.tor.abelian₂) :=
    Formalism.L2.KerInert.Dict.formal_logarithm_agree p _ wq hwq
  rw [hW2, hu2] at hlog
  have hlog' : PowerSeries.C (((C.u⁻¹ : ℂ_[p]ˣ) : ℂ_[p])) * (flog (C • wModel lam B.tor.abelian₂) wq).subst h =
      PowerSeries.C a⁻¹ * Formalism.InvariantFactorPaths.G7.lgF ℂ_[p] p := by
    rw [hfl, ← hlog, ← mul_assoc, ← map_mul]
    congr 2
    field_simp
  have hε0 : (ε : ℂ_[p]) ≠ 0 := by
    intro h0; have h1 : ‖(ε : ℂ_[p])‖ = 1 := hε; rw [h0, norm_zero] at h1; exact zero_ne_one h1
  obtain ⟨Uu, hUu, hE⟩ := ePartS h5 (g2 : ℂ_[p]) (g3 : ℂ_[p]) (ε : ℂ_[p]) (s2 : ℂ_[p]) a hε0 ha0 lam B.tor.abelian₂ C wq
    hsg hunit h hh0 hhI hlog'
  have hphL : Formalism.L2.Th1.Top.phL p g2 g3 s2 ε =
      Formalism.L2.Th1.D.phFF p (g2 : ℂ_[p]) (g3 : ℂ_[p]) (s2 : ℂ_[p]) (ε : ℂ_[p]) :=
    Formalism.L2.Th1.E.Joints.map_phFF (MaximalUnramifiedExtension p).subtype hp2 g2 g3 s2 ε
  refine ⟨?_, h, Uu, hh0, hhI, hh1, hlog', hUu, ?_⟩
  · rw [hphL]; exact Formalism.L2.Th1.D.FAux.cc_phFF hp2 _ _ _ _
  · rw [hE, hphL]; rfl
end Formalism.L2.KerInert.MModelS
