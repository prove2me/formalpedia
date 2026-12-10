-- Prove2me | solution 1 for Formalism.L2.Ker.md_bad
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-10T08:49:10.723217+00:00
-- url     : https://prove2.me/submissions/ba4873da-b4a8-4671-8c0a-fa36ab587082

import Mathlib
import Definitions.hex_2b.hex_6c.Def_Formalism_LocalToGlobal_KernelLattices_MuProd
import Definitions.hex_66.hex_f7.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_PenultimateKernelDiamondInvariant
import Definitions.hex_89.hex_37.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_LocalProductMeasures_AbsoluteValueInertPrimes
import Definitions.hex_7b.hex_e1.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_LocalProductMeasures_TwistComponentsCompatibleSystem
import Definitions.hex_bb.hex_f7.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_LocalProductMeasures_TwistValueAtUniformizer
import Definitions.hex_60.hex_57.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_LocalProductMeasures_XiProd
import Definitions.hex_f1.hex_59.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_LocalProductMeasures_HeckeCharacterCompatibleSystem
import Definitions.hex_ab.hex_cb.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_LocalProductMeasures_MlZFacSupport
import Definitions.hex_b7.hex_86.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_LocalProductMeasures_HilbertNinetyNormOne
import Definitions.hex_4d.hex_1b.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_LocalProductMeasures_MqRowSGUnif
import Definitions.hex_d9.hex_7d.Def_Formalism_LocalToGlobal_Columns_RowFormsSel
import Definitions.hex_5d.hex_87.Def_Formalism_LocalToGlobal_Columns_DetChrJoint
import Definitions.hex_13.hex_9a.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_LocalProductMeasures
import Theorems.hex_70.hex_fd.Thm_Formalism_L2_Ker_OneAt_zpow
import Theorems.hex_33.hex_88.Thm_Formalism_L2_Ker_OneAt_of_mem
import Theorems.hex_18.hex_ef.Thm_Formalism_L2_Ker_md_key
import Theorems.hex_37.hex_40.Thm_Formalism_L2_Ker_md_sys
import Theorems.hex_3c.hex_64.Thm_Formalism_L2_Ker_md_split
import Theorems.hex_20.hex_24.Thm_Formalism_L2_Ker_md_coe_ne
import Theorems.hex_47.hex_8d.Thm_Formalism_ELL_FormalGroupPointsParam_Ev_mul
import Theorems.hex_42.hex_29.Thm_Formalism_ELL_FormalGroupQuadraticJets_hv
import Theorems.hex_9e.hex_14.Thm_Formalism_FG_InjVAux_Good_mul
import Theorems.hex_17.hex_2f.Thm_Formalism_FG_InjVAux_HasOrd_mul
import Theorems.hex_b2.hex_6e.Thm_Formalism_FG_InvIntVAux_Low_mul
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_5f.hex_1e.Thm_Formalism_G_LogCR_Agree_mul
import Theorems.hex_33.hex_3e.Thm_Formalism_G_LogP_hb0
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_58.hex_0f.Thm_Formalism_HermitianLattices_ExpSeriesBivariate_ExpSeriesAddition_CT_mul
import Theorems.hex_61.hex_81.Thm_Formalism_HermitianLattices_ExpSeriesBivariate_ExpSeriesAddition_Low_mul
import Theorems.hex_17.hex_1c.Thm_Formalism_L2_Col_BasePi_ne_zero
import Theorems.hex_a5.hex_c2.Thm_Formalism_L2_Col_BasePi_star_ne_zero
import Theorems.hex_54.hex_02.Thm_Formalism_L2_Col_IntAt_mul
import Theorems.hex_20.hex_bf.Thm_Formalism_L2_Col_MapsI_mul
import Theorems.hex_ac.hex_e8.Thm_Formalism_L2_Col_SameAt_symm
import Theorems.hex_0f.hex_1a.Thm_Formalism_L2_Col_SameAt_trans
import Theorems.hex_fc.hex_15.Thm_Formalism_L2_Col_ciIntAt_sub
import Theorems.hex_10.hex_08.Thm_Formalism_L2_Col_ciQ_mem
import Theorems.hex_d9.hex_6a.Thm_Formalism_L2_Col_ciQ_ne_zero
import Theorems.hex_bb.hex_63.Thm_Formalism_L2_Col_redP_sub
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_05.hex_47.Thm_Formalism_L2_Host_HChar_IsUnitary_mul
import Theorems.hex_2a.hex_12.Thm_Formalism_L2_Host_HChar_LevelLe_mul
import Theorems.hex_b4.hex_c8.Thm_Formalism_L2_Host_HChar_ResEta_mul
import Theorems.hex_a8.hex_18.Thm_Formalism_L2_Host_HChar_TrivOn_mul
import Theorems.hex_e3.hex_0d.Thm_Formalism_L2_Host_HChar_UnrAt_mul
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_3b.hex_41.Thm_Formalism_L2_Ker_Cong1_symm
import Theorems.hex_3a.hex_97.Thm_Formalism_L2_Ker_IntOff_mul
import Theorems.hex_61.hex_9e.Thm_Formalism_L2_Ker_OneAt_mul
import Theorems.hex_eb.hex_36.Thm_Formalism_L2_Ker_OneAt_val_eq_one
import Theorems.hex_54.hex_d0.Thm_Formalism_L2_Ker_SNum_mul
import Theorems.hex_e4.hex_5d.Thm_Formalism_L2_Ker_hecke_character_evaluation
import Theorems.hex_ea.hex_2b.Thm_Formalism_L2_Ker_hecke_character_local_behaviour
import Theorems.hex_f2.hex_7d.Thm_Formalism_L2_Ker_isUnit_div_pow_valuation
import Theorems.hex_76.hex_07.Thm_Formalism_L2_Ker_local_factor_over_two
import Theorems.hex_c3.hex_0a.Thm_Formalism_L2_Ker_mh_val_lt
import Theorems.hex_9b.hex_06.Thm_Formalism_L2_Ker_mh_val_sq
import Theorems.hex_83.hex_5a.Thm_Formalism_L2_Ker_mh_val_unif
import Theorems.hex_5f.hex_54.Thm_Formalism_L2_Ker_mh_val_unit
import Theorems.hex_75.hex_be.Thm_Formalism_L2_Ker_prime_approximation_holds
import Theorems.hex_e7.hex_03.Thm_Formalism_L2_Ker_twist_value_at_q
import Theorems.hex_8b.hex_3b.Thm_Formalism_L2_Th1_A_IsDer_toDerivation_apply
import Theorems.hex_d6.hex_24.Thm_Formalism_L2_Th1_A_dLDR_apply
import Theorems.hex_34.hex_e9.Thm_Formalism_L2_Th1_A_dLD_apply
import Theorems.hex_7b.hex_47.Thm_Formalism_L2_Th1_C_Clo_CoeffCont_mul
import Theorems.hex_30.hex_54.Thm_Formalism_L2_Th1_E_AnaSys_Rd_mul
import Theorems.hex_13.hex_76.Thm_Formalism_L2_Th1_F_TaylorWp_T_mul
import Theorems.hex_dc.hex_65.Thm_Formalism_L2_Th1_H_IsQuadFn0_symm
import Theorems.hex_07.hex_ef.Thm_Formalism_L2_Th1_H_IsQuadFn_symm
import Theorems.hex_ba.hex_3d.Thm_Formalism_LT_CoeffP_Bd_mul
import Theorems.hex_b7.hex_dd.Thm_Formalism_LT_InvIntP_Low_mul
import Theorems.hex_88.hex_3a.Thm_Formalism_LT_LTL_Cong_mul
import Theorems.hex_b2.hex_88.Thm_Formalism_LT_LTL_Near_mul
import Theorems.hex_70.hex_47.Thm_Formalism_MainNotions_GL3Columns_IsRatU_mul
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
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
import Theorems.hex_0e.hex_fd.Thm_P2M_Formalism_L2_Col_intAt_of_redP_ne_zero__cdf60ef3f70a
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
open NumberField IsDedekindDomain
open scoped TensorProduct
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Ker
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col
open Formalism.L2.Host
open Classical
variable {X : Fields} {Pr : Primes X} {R : Ranks} {Ch : Chars X Pr R.m}
  {sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)} {S : Set ℕ}
  {mu : Tup X.F X.E X.K S}
namespace Formalism.L2.Ker
theorem _root_.solution (hX : X.Ok) (hPr : Pr.Ok) (hsel : IsSel X sel) {σ₀ : X.K →+* ℂ} {e : X.Tau → ℚ} {j : Fin R.m} {χ : HChar X.E}
    (hχ : IsMu0 Ch σ₀ e j χ) {P : HeightOneSpectrum (𝓞 X.E)} (hP : P ∈ rowSG Pr sel mu)
    (hq2 : ((Col.qOf P : ℕ) : 𝓞 X.E) ∉ P.asIdeal ^ 2) {v : HeightOneSpectrum (𝓞 X.F)} (hv : P.asIdeal.under (𝓞 X.F) = v.asIdeal)
    (x qu : X.Eˣ) (hqu : (qu : X.E) = ((Col.qOf P : ℕ) : X.E)) :
    ∃ (c : X.Eˣ) (c₀ : 𝓞 X.E), (c : X.E) = (c₀ : X.E) ∧
      Ideal.Quotient.mk P.asIdeal c₀ = redP P (((x : X.E) / star (x : X.E)) / ((Col.qOf P : ℕ) : X.E) ^ LocE.vP P (Col.qOf P) ((x : X.E) / star (x : X.E))) ∧
      c₀ - 1 ∈ (conjPrime₂ P).asIdeal ∧ P.valuation X.E (c : X.E) = 1 ∧
      muLam σ₀ χ (mu : Chr X.F X.E X.K) v x =
        (χ.locK P qu * Units.map σ₀.toMonoidHom (qVal (mu : Chr X.F X.E X.K) P)) ^ LocE.vP P (Col.qOf P) ((x : X.E) / star (x : X.E)) *
          (χ.locK P c * Units.map σ₀.toMonoidHom (lamX (mu : Chr X.F X.E X.K) v c)) := by
  have hsys := md_sys (Ch := Ch) (sel := sel) (mu := mu) hX hPr hsel hχ
  have hne : conjPrime₂ P ≠ P := md_split hX hPr hsel hP
  have hq : ((Col.qOf P : ℕ) : 𝓞 X.E) ∈ P.asIdeal := ciQ_mem P
  set q : ℕ := Col.qOf P with hqdef
  set z : X.E := (x : X.E) / star (x : X.E) with hz
  have hz0 : z ≠ 0 := div_ne_zero x.ne_zero (star_ne_zero.2 x.ne_zero)
  set n : ℤ := LocE.vP P q z with hn
  have hu : IsUnit (redP P (z / (q : X.E) ^ n)) := isUnit_div_pow_valuation q hq hq2 z hz0
  have hq0 : (q : X.E) ≠ 0 := ciQ_ne_zero hq2
  have hoth : ∀ P' : HeightOneSpectrum (𝓞 X.E), P' ≠ P → P'.asIdeal.under (𝓞 X.F) = v.asIdeal → P' = conjPrime₂ P := by
    intro P' h1 h2
    rcases local_factor_over_two X hX P P' (h2.trans hv.symm) with h3 | h3
    · exact absurd h3 h1
    · exact h3
  obtain ⟨b, hb0, hb1, hb2⟩ := prime_approximation_holds X.E P (conjPrime₂ P) (Ne.symm hne) ((q : ℕ) : 𝓞 X.E)
  obtain ⟨t, ht⟩ := Ideal.Quotient.mk_surjective (redP P (z / (q : X.E) ^ n))
  obtain ⟨c₀, hc0, hc1, hc2⟩ := prime_approximation_holds X.E P (conjPrime₂ P) (Ne.symm hne) t
  have hmk : Ideal.Quotient.mk P.asIdeal c₀ = redP P (z / (q : X.E) ^ n) := by
    rw [← ht]
    exact Ideal.Quotient.eq.2 (Ideal.pow_le_self two_ne_zero hc1)
  set w : X.Eˣ := Units.mk0 (b : X.E) (md_coe_ne hb0) with hw
  set c : X.Eˣ := Units.mk0 (c₀ : X.E) (md_coe_ne hc0) with hc
  have hvq : P.valuation X.E (q : X.E) = WithZero.exp (-1 : ℤ) := by
    have := mh_val_unif hq hq2
    simpa using this
  have hvu : P.valuation X.E (z / (q : X.E) ^ n) = 1 := mh_val_unit hu
  have hIu : IntAt P (z / (q : X.E) ^ n) := intAt_of_redP_ne_zero₂ hu.ne_zero

  have hwq : OneAt P ((w : X.E) / (q : X.E)) := by
    unfold OneAt
    have e1 : (w : X.E) / (q : X.E) - 1 = (((b - ((q : ℕ) : 𝓞 X.E) : 𝓞 X.E)) : X.E) / (q : X.E) := by
      rw [hw, Units.val_mk0]
      push_cast
      field_simp
    rw [e1, map_div₀, hvq]
    refine (div_lt_one₀ (by simp)).2 (lt_of_le_of_lt (mh_val_sq hb1) ?_)
    exact WithZero.exp_lt_exp.2 (by norm_num)

  have hcu : OneAt P ((c : X.E) / (z / (q : X.E) ^ n)) := by
    unfold OneAt
    have hu0 : z / (q : X.E) ^ n ≠ 0 := div_ne_zero hz0 (zpow_ne_zero _ hq0)
    have e1 : (c : X.E) / (z / (q : X.E) ^ n) - 1 = ((c₀ : X.E) - z / (q : X.E) ^ n) / (z / (q : X.E) ^ n) := by
      rw [hc, Units.val_mk0]
      field_simp
    rw [e1, map_div₀, hvu, div_one]
    refine mh_val_lt (ciIntAt_sub (IntAt.coe P c₀) hIu) ?_
    rw [redP_sub (IntAt.coe P c₀) hIu, reduction_coe, hmk, sub_self]
  have hcP : P.valuation X.E (c : X.E) = 1 := by
    have := hcu.val_eq_one
    rwa [map_div₀, hvu, div_one] at this
  have hw1 : OneAt (conjPrime₂ P) (w : X.E) := OneAt.of_mem hb2
  have hc1' : OneAt (conjPrime₂ P) (c : X.E) := OneAt.of_mem hc2
  have hk := md_key hX hsys hv hne x w c n hw1 hc1' (by
    have e : (w : X.E) ^ n * (c : X.E) / z = ((w : X.E) / (q : X.E)) ^ n * ((c : X.E) / (z / (q : X.E) ^ n)) := by
      rw [div_zpow]
      have := zpow_ne_zero n hq0
      field_simp
    rw [e]
    exact (hwq.zpow n).mul hcu)
  refine ⟨c, c₀, rfl, hmk, hc2, hcP, ?_⟩
  rw [hk]
  have e1 : lamH (F := X.F) χ v w = χ.locK P qu := by
    rw [hecke_character_evaluation X.F X.E _ hχ.tame v P hv w (fun P' h1 h2 => by rw [hoth P' h1 h2]; exact hw1)]
    have := (hecke_character_local_behaviour X.E χ P).1 (hχ.tame P) (w / qu) (by rw [Units.val_div_eq_div_val, hqu]; exact hwq)
    rw [map_div, div_eq_one] at this
    exact this
  have e2 : lamX (mu : Chr X.F X.E X.K) v w = qVal (mu : Chr X.F X.E X.K) P :=
    twist_value_at_q X.F X.E X.K S mu v P hv hq2 w b rfl hb1 (fun P' h1 h2 => by rw [hoth P' h1 h2]; exact hb2)
  have e3 : lamH (F := X.F) χ v c = χ.locK P c :=
    hecke_character_evaluation X.F X.E _ hχ.tame v P hv c (fun P' h1 h2 => by rw [hoth P' h1 h2]; exact hc1')
  unfold muLam
  rw [MonoidHom.mul_apply, MonoidHom.mul_apply, MonoidHom.comp_apply, MonoidHom.comp_apply, e1, e2, e3]
end Formalism.L2.Ker
