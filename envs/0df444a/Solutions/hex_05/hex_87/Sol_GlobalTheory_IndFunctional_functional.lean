-- Prove2me | solution 1 for GlobalTheory.IndFunctional.functional
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T20:19:34.502213+00:00
-- url     : https://prove2.me/submissions/c2c812e0-99a1-488a-b871-47b76095f8b5

import Mathlib
import Definitions.hex_33.hex_82.Def_Formalism_PeriodIntegrals_DSInfCharCap
import Definitions.hex_59.hex_a5.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_PseudoCoefficientSeparation
import Definitions.hex_8d.hex_47.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HarishChandraModulesOn
import Definitions.hex_1a.hex_cf.Def_Formalism_RealPlaceAnalysis_StatementE
import Definitions.hex_8a.hex_cf.Def_Formalism_RealPlaceAnalysis_StatementB
import Definitions.hex_7c.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_InducedKFiniteRestrictionStatement
import Definitions.hex_45.hex_19.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CommutingIsometriesCommonEigenvectorStatement
import Definitions.hex_a1.hex_88.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_KStableSubspaceExponentFunctional
import Theorems.hex_01.hex_b9.Thm_GlobalTheory_IndFunctional_exists_factor
import Theorems.hex_58.hex_0e.Thm_GlobalTheory_IndFunctional_apply_one_eq_zero
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_36.Thm_Formalism_FrobeniusOrbits_Principal_pairing
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_c3.hex_70.Thm_Formalism_HC_HostRaw_ActsAs_unique
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_89.hex_a6.Thm_Formalism_IndefR_Lift_IsAdjOf_unique
import Theorems.hex_20.hex_f5.Thm_Formalism_IndefR_Lift_IsBu_unique
import Theorems.hex_f3.hex_37.Thm_Formalism_IndefR_Lift_IsIo_unique
import Theorems.hex_67.hex_a5.Thm_Formalism_IndefR_Lift_IsKap_unique
import Theorems.hex_2c.hex_cd.Thm_Formalism_IndefR_Lift_IsLamP_unique
import Theorems.hex_f3.hex_0f.Thm_Formalism_IndefR_Lift_IsThetaP_unique
import Theorems.hex_81.hex_cb.Thm_Formalism_L2_Host_ActsAs_unique
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_3c.hex_76.Thm_GlobalTheory_AdelicU_embOverOf_val
import Theorems.hex_de.hex_5c.Thm_GlobalTheory_AdelicU_heightGL_one
import Theorems.hex_f1.hex_3d.Thm_GlobalTheory_AdelicU_height_one
import Theorems.hex_6d.hex_40.Thm_GlobalTheory_AdelicU_infEmb_tmul
import Theorems.hex_b0.hex_b7.Thm_GlobalTheory_AdelicU_restrictedEquiv_apply
import Theorems.hex_45.hex_7c.Thm_GlobalTheory_Dec_IsFdegG_unique
import Theorems.hex_cf.hex_0b.Thm_GlobalTheory_Dec_IsOpOf_unique
import Theorems.hex_45.hex_84.Thm_GlobalTheory_GKModule_mem_kFinVec
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_d7.hex_9e.Thm_GlobalTheory_IndefiniteRowSideFullHecke_InvariantRadonFibre_fibreIntegral_mk
import Theorems.hex_eb.hex_1e.Thm_GlobalTheory_LeviIso_IsFrame_ext
import Theorems.hex_93.hex_37.Thm_GlobalTheory_LocalLattice_hermPairing_apply
import Theorems.hex_fe.hex_08.Thm_GlobalTheory_Orb_IsCharFn_unique
import Theorems.hex_8b.hex_6c.Thm_GlobalTheory_Orb_IsQuotMeasure_unique
import Theorems.hex_1a.hex_31.Thm_GlobalTheory_RealInd_IsIndModel_unique
import Theorems.hex_56.hex_b1.Thm_GlobalTheory_RealInd_mem_indFun_top
import Theorems.hex_8f.hex_7e.Thm_GlobalTheory_RestrMeas_IsHaarProd_unique
import Theorems.hex_90.hex_91.Thm_GlobalTheory_RestrMeas_IsRestrGroup_exists_factor
import Theorems.hex_7b.hex_f0.Thm_GlobalTheory_RestrMeas_normHaar_self
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_9e.hex_06.Thm_GlobalTheory_SmoothGlob_stdOp_apply
import Theorems.hex_7a.hex_22.Thm_GlobalTheory_T_commuting_isometries_common_eigenvector
import Theorems.hex_fb.hex_9b.Thm_GlobalTheory_T_induced_k_finite_restriction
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
import Theorems.hex_e4.hex_dd.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_add
import Theorems.hex_42.hex_b8.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_cc
import Theorems.hex_fd.hex_07.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_eq_zero
import Theorems.hex_6f.hex_10.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_intCast
import Theorems.hex_cb.hex_3e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_inv
import Theorems.hex_6c.hex_e1.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_mul
import Theorems.hex_88.hex_d7.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_natCast
import Theorems.hex_b2.hex_3f.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_neg
import Theorems.hex_dd.hex_5b.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_one
import Theorems.hex_c7.hex_78.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_sub
import Theorems.hex_1d.hex_5e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_zero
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
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.AdelicU.embOverOf_val
attribute [local simp] GlobalTheory.AdelicU.heightGL_one
attribute [local simp] GlobalTheory.AdelicU.height_one
attribute [local simp] GlobalTheory.AdelicU.infEmb_tmul
attribute [local simp] GlobalTheory.AdelicU.restrictedEquiv_apply
attribute [local simp] GlobalTheory.GKModule.mem_kFinVec
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk
attribute [local simp] GlobalTheory.IndefiniteRowSideFullHecke.InvariantRadonFibre.fibreIntegral_mk
attribute [local simp] GlobalTheory.LocalLattice.hermPairing_apply
attribute [local simp] GlobalTheory.RestrMeas.normHaar_self
attribute [local simp] GlobalTheory.SmoothGlob.stdOp_apply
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
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_add
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_cc
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_eq_zero
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_intCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_inv
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_mul
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_natCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_neg
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_one
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_sub
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_zero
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
open MeasureTheory Matrix Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.FlagMeas GlobalTheory.GKModule GlobalTheory.RealInd GlobalTheory.OpTrace
open GlobalTheory.SmoothGlob (lieSet)
open GlobalTheory.Dec (IsHaarSub HasInfChar UEquiv gelfVal)
open GlobalTheory.Orb (IsPseudoCoeff ujMat ujRep)
open scoped InnerProductSpace
open PI.DSInfCharCap (actU Egl)
open GlobalTheory GlobalTheory.IndFunctional
namespace GlobalTheory.IndFunctional
theorem _root_.solution : GlobalTheory.Published.Langlands.Induced → ∀ (n : ℕ) (ε : Fin n → Bool) (I : IndModule ε) (h : 0 < I.a), I.j ⟨0, h⟩ = 1 → ∀ H₀ T : Matrix (Fin n) (Fin n) ℂ, H₀ ∈ lieSet ε → T ∈ lieSet ε → (∀ x : ℝ, IsSplit ε I.W (Pi.single ⟨0, h⟩ x) (expG ε H₀ x)) → (∀ θ : ℝ, expG ε T θ ∈ KG ε ⊓ I.M ∧ ∀ m ∈ I.M, expG ε T θ * m = m * expG ε T θ) → ∀ Y : Submodule ℂ I.H, Y ≤ kFinVec ε I.ρ → Y ≠ ⊥ → IsKStableOn ε I.ρ Y → ∃ (ℓ : I.H →ₗ[ℂ] ℂ) (γ : ℂ), (∃ y ∈ Y, ℓ y ≠ 0) ∧ (∀ X ∈ lieSet ε, (∀ t, expG ε X t ∈ flagN ε I.W) → ∀ w ∈ kFinVec ε I.ρ, ℓ (dRep I.ρ X w) = 0) ∧ (∀ w ∈ kFinVec ε I.ρ, ℓ (dRep I.ρ H₀ w) = (I.s ⟨0, h⟩ + n - 1) * ℓ w) ∧ ∀ w ∈ kFinVec ε I.ρ, ℓ (dRep I.ρ T w) = γ * ℓ w := by
  intro hInd n ε I h hj H₀ T hH₀ hT hsp hTθ Y hYk hY0 hYs
  obtain ⟨-, -, -, hkf, hder, -⟩ := hInd n ε I
  obtain ⟨hσ, -⟩ := I.temp.2.2
  have huM1 : uMat (1 : UJ ε) = 1 := rfl
  have hσ1 : I.σ 1 = 1 := hσ.1.1
  have hσmul : ∀ a ∈ I.M, ∀ b ∈ I.M, I.σ (uMat (a * b)) = (I.σ (uMat a)).comp (I.σ (uMat b)) :=
    fun a ha b hb => hσ.1.2 _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
  have hσiso : ∀ m ∈ I.M, ∀ x, ‖I.σ (uMat m) x‖ = ‖x‖ := fun m hm x => hσ.2.1 _ ⟨m, hm, rfl⟩ x
  have hinner : ∀ m ∈ I.M, ∀ a b, ⟪I.σ (uMat m) a, I.σ (uMat m) b⟫_ℂ = ⟪a, b⟫_ℂ := fun m hm a b =>
    (⟨(I.σ (uMat m)).toLinearMap, hσiso m hm⟩ : I.V →ₗᵢ[ℂ] I.V).inner_map_map a b
  have hN1 : (1 : UJ ε) ∈ flagN ε I.W := ⟨fun i y _ => by simp [huM1], fun y _ => by simp [huM1]⟩
  have law : ∀ f : I.fns, ∀ u ∈ flagN ε I.W, ∀ m ∈ I.M, ∀ x t, IsSplit ε I.W x t →
      f.1 (u * m * t) = Complex.exp (pairing I.j (I.s + rho n I.j) x) • I.σ (uMat m) (f.1 1) := by
    intro f u hu m hm x t ht
    simpa using (mem_indFun_top.1 f.2).2 u hu m hm x t ht 1
  have law0 : ∀ f : I.fns, ∀ u ∈ flagN ε I.W, ∀ m ∈ I.M, f.1 (u * m) = I.σ (uMat m) (f.1 1) := by
    intro f u hu m hm
    simpa [pairing] using law f u hu m hm 0 1 isSplit_one
  have kf : ∀ w ∈ kFinVec ε I.ρ, ∃ f : I.fns, IsKFinFun f.1 ∧ I.ι f = w := fun w hw => (hkf w).1 hw
  have dat1 : ∀ X ∈ lieSet ε, ∀ w ∈ kFinVec ε I.ρ, ∃ f f' : I.fns, I.ι f = w ∧ I.ι f' = dRep I.ρ X w ∧
      HasDerivAt (fun t : ℝ => f.1 (expG ε X t)) (f'.1 1) 0 := by
    intro X hX w hw
    obtain ⟨f, hfk, rfl⟩ := kf w hw
    obtain ⟨f', hd, he⟩ := hder f hfk X hX
    exact ⟨f, f', rfl, he.symm, by simpa using hd 1⟩

  obtain ⟨y, hyY, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hY0
  obtain ⟨f, hfk, rfl⟩ := kf y (hYk hyY)
  have hf0 : f.1 ≠ 0 := fun e => hy0 (by rw [show f = 0 from Subtype.ext e, map_zero])
  obtain ⟨k₀, hk₀, hfk₀⟩ := (GlobalTheory.T.induced_k_finite_restriction n ε I.toDatum f.1 f.2 hfk).2.2 hf0
  let f₁ : I.fns := ⟨fun g => f.1 (g * k₀), indFun_mul_right f.2 trivial⟩
  have hf₁k : IsKFinFun f₁.1 := by
    have hle : Submodule.span ℂ {φ : UJ ε → I.V | ∃ k ∈ KG ε, φ = fun g => f₁.1 (g * k)} ≤
        Submodule.span ℂ {φ : UJ ε → I.V | ∃ k ∈ KG ε, φ = fun g => f.1 (g * k)} := by
      refine Submodule.span_mono ?_
      rintro φ ⟨k, hk, rfl⟩
      exact ⟨k * k₀, mul_mem hk hk₀, by funext g; simp [f₁, mul_assoc]⟩
    haveI : FiniteDimensional ℂ (Submodule.span ℂ {φ : UJ ε → I.V | ∃ k ∈ KG ε, φ = fun g => f.1 (g * k)}) := hfk
    exact Submodule.finiteDimensional_of_le hle
  have hy₁ : I.ρ (uMat k₀) (I.ι f) = I.ι f₁ := I.model.transl k₀ trivial f f₁ fun g => rfl
  have hy₁Y : I.ι f₁ ∈ Y := hy₁ ▸ hYs (uMat k₀) hk₀ _ hyY
  have hx₀ : f₁.1 1 ≠ 0 := by simpa [f₁] using hfk₀
  obtain ⟨U, hUfd, hx₀U, hUst⟩ := (GlobalTheory.T.induced_k_finite_restriction n ε I.toDatum f₁.1 f₁.2 hf₁k).2.1

  have hum : ∀ θ, (expG ε T θ)⁻¹ ∈ KG ε ⊓ I.M := fun θ => inv_mem (hTθ θ).1
  obtain ⟨v, -, hvx, hv⟩ := GlobalTheory.T.commuting_isometries_common_eigenvector U hUfd (fun θ => I.σ (uMat (expG ε T θ)⁻¹)) (f₁.1 1) hx₀U hx₀
    (fun θ x hx => hUst _ (hum θ) x hx) (fun θ x => hσiso _ (hum θ).2 x) (fun θ θ' x => by
      rw [← ContinuousLinearMap.comp_apply, ← hσmul _ (hum θ).2 _ (hum θ').2, ← ContinuousLinearMap.comp_apply,
        ← hσmul _ (hum θ').2 _ (hum θ).2, (Commute.inv_left ((hTθ θ).2 _ (hum θ').2)).eq])
  choose c hc using hv
  have key : ∀ θ x, ⟪v, I.σ (uMat (expG ε T θ)) x⟫_ℂ = starRingEnd ℂ (c θ) * ⟪v, x⟫_ℂ := by
    intro θ x
    have h1 : I.σ (uMat (expG ε T θ)⁻¹) (I.σ (uMat (expG ε T θ)) x) = x := by
      rw [← ContinuousLinearMap.comp_apply, ← hσmul _ (hum θ).2 _ (hTθ θ).1.2, inv_mul_cancel, huM1, hσ1]
      rfl
    rw [← hinner _ (hum θ).2, h1, hc θ, inner_smul_left]

  obtain ⟨ℓ, hℓ⟩ := exists_factor I.ι ((innerSL ℂ v).toLinearMap ∘ₗ (LinearMap.proj 1) ∘ₗ I.fns.subtype)
    (fun a ha => by simp [apply_one_eq_zero I a ha])
  have hℓ' : ∀ a : I.fns, ℓ (I.ι a) = ⟪v, a.1 1⟫_ℂ := fun a => by rw [hℓ]; rfl
  have hinD : ∀ {F : ℝ → I.V} {F' : I.V}, HasDerivAt F F' 0 → HasDerivAt (fun t => ⟪v, F t⟫_ℂ) ⟪v, F'⟫_ℂ 0 :=
    fun hF => (((innerSL ℂ v).restrictScalars ℝ).hasFDerivAt).comp_hasDerivAt (0 : ℝ) hF
  have lawT : ∀ (g : I.fns) θ, ⟪v, g.1 (expG ε T θ)⟫_ℂ = starRingEnd ℂ (c θ) * ⟪v, g.1 1⟫_ℂ := by
    intro g θ
    have := law0 g 1 hN1 _ (hTθ θ).1.2
    rw [one_mul] at this
    rw [this, key]

  obtain ⟨f₁', hd₁, -⟩ := hder f₁ hf₁k T hT
  set γ := ⟪v, f₁'.1 1⟫_ℂ / ⟪v, f₁.1 1⟫_ℂ
  have hg : HasDerivAt (fun θ : ℝ => starRingEnd ℂ (c θ)) γ 0 := by
    have := (hinD (by simpa using hd₁ 1)).div_const ⟪v, f₁.1 1⟫_ℂ
    have e : (fun θ : ℝ => starRingEnd ℂ (c θ)) = fun θ => ⟪v, f₁.1 (expG ε T θ)⟫_ℂ / ⟪v, f₁.1 1⟫_ℂ := by
      funext θ
      rw [lawT, mul_div_assoc, div_self hvx, mul_one]
    rw [e]
    exact this
  refine ⟨ℓ, γ, ⟨I.ι f₁, hy₁Y, by rw [hℓ']; exact hvx⟩, ?_, ?_, ?_⟩
  · intro X hX hXN w hw
    obtain ⟨g, g', rfl, he, hd⟩ := dat1 X hX w hw
    rw [← he, hℓ']
    have hconst : (fun t : ℝ => g.1 (expG ε X t)) = fun _ => g.1 1 := funext fun t => by
      simpa [huM1, hσ1] using law0 g _ (hXN t) 1 (one_mem _)
    rw [hconst] at hd
    rw [hd.unique (hasDerivAt_const _ _), inner_zero_right]
  · intro w hw
    obtain ⟨g, g', rfl, he, hd⟩ := dat1 H₀ hH₀ w hw
    rw [← he, hℓ', hℓ']
    have hIio : Finset.Iio (⟨0, h⟩ : Fin I.a) = ∅ := by
      ext l; simp [Fin.lt_iff_val_lt_val]
    have hpair : ∀ t : ℝ, pairing I.j (I.s + rho n I.j) (Pi.single ⟨0, h⟩ t) = (I.s ⟨0, h⟩ + n - 1) * t := by
      intro t
      rw [pairing, Finset.sum_eq_single ⟨0, h⟩]
      · simp [hj, rho, hIio]
        left; ring
      · intro b _ hb; simp [Pi.single_apply, hb]
      · simp
    have hfun : (fun t : ℝ => g.1 (expG ε H₀ t)) = fun t : ℝ => Complex.exp ((I.s ⟨0, h⟩ + n - 1) * t) • g.1 1 :=
      funext fun t => by
        have := law g 1 hN1 1 (one_mem _) _ _ (hsp t)
        rw [one_mul, one_mul, hpair, huM1, hσ1] at this
        simpa using this
    rw [hfun] at hd
    have hd' : HasDerivAt (fun t : ℝ => Complex.exp ((I.s ⟨0, h⟩ + n - 1) * t) • g.1 1)
        ((I.s ⟨0, h⟩ + n - 1) • g.1 1) 0 := by
      have := (((hasDerivAt_id (0 : ℝ)).ofReal_comp.const_mul (I.s ⟨0, h⟩ + n - 1)).cexp).smul_const (g.1 1)
      simpa using this
    rw [hd.unique hd', inner_smul_right]
  · intro w hw
    obtain ⟨g, g', rfl, he, hd⟩ := dat1 T hT w hw
    rw [← he, hℓ', hℓ']
    have h2 := hinD hd
    have h3 : HasDerivAt (fun θ : ℝ => ⟪v, g.1 (expG ε T θ)⟫_ℂ) (γ * ⟪v, g.1 1⟫_ℂ) 0 := by
      have e : (fun θ : ℝ => ⟪v, g.1 (expG ε T θ)⟫_ℂ) = fun θ => starRingEnd ℂ (c θ) * ⟪v, g.1 1⟫_ℂ := by
        funext θ
        rw [lawT]
      rw [e]
      exact hg.mul_const ⟪v, g.1 1⟫_ℂ
    exact h2.unique h3
end GlobalTheory.IndFunctional
