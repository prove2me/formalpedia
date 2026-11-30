-- Prove2me | solution 1 for CompanionTheory.D.gk.HC.uAdm_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-30T16:49:23.444731+00:00
-- url     : https://prove2.me/submissions/14b6471d-6dbe-48c3-a742-c82051de13eb

import Definitions.hex_cc.hex_bd.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_AnalyticIntertwiners_SecondDerivativeHolds
import Definitions.hex_12.hex_ce.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_AnalyticIntertwiners_KSpanFinB
import Theorems.hex_db.hex_ca.Thm_CompanionTheory_D_gk_HC_kSpan_top_B
import Theorems.hex_49.hex_28.Thm_CompanionTheory_D_gk_HC_kSpan_fin_B
import Theorems.hex_ed.hex_18.Thm_CompanionTheory_D_gk_HC_intertwiner_comm_kset
import Theorems.hex_a0.hex_60.Thm_CompanionTheory_D_gk_HC_kRel_resB
import Theorems.hex_09.hex_66.Thm_CompanionTheory_D_gk_HC_kUnit_resB
import Theorems.hex_42.hex_d3.Thm_CompanionTheory_D_gk_HC_resB_apply
import Theorems.hex_74.hex_36.Thm_CompanionTheory_D_gk_admitted_FinOfPIAux_diag_apply
import Theorems.hex_8e.hex_e0.Thm_CompanionTheory_D_gk_admitted_word_cons
import Theorems.hex_23.hex_e6.Thm_CompanionTheory_D_gk_admitted_word_nil
import Theorems.hex_46.hex_52.Thm_CompanionTheory_HCMult_harish_chandra_multiplicity
import Theorems.hex_d4.hex_f0.Thm_CompanionTheory_LimBd_URep_UnitaryRep_IsEquivalent_symm
import Theorems.hex_91.hex_c3.Thm_CompanionTheory_LimBd_URep_UnitaryRep_coe_restrict_apply
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_ac.hex_09.Thm_Formalism_NormUnitaryCountingLemmas_CoefficientBoundLemmas_key
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_44.hex_a3.Thm_Formalism_REAL_mem_compact_span_self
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
import Theorems.hex_69.hex_34.Thm_ReciprocityTheory_ChartRestriction_DS_HW_uq_exists_isometry
import Theorems.hex_1d.hex_d7.Thm_ReciprocityTheory_ChartRestriction_DS_isDerivedOn_smE
import Theorems.hex_b7.hex_c5.Thm_ReciprocityTheory_ChartRestriction_DS_kStable_of_isKStableSub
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
attribute [local simp] CompanionTheory.D.gk.admitted.FinOfPIAux.diag_apply
attribute [local simp] CompanionTheory.D.gk.admitted.word_cons
attribute [local simp] CompanionTheory.D.gk.admitted.word_nil
attribute [local simp] CompanionTheory.LimBd.URep.UnitaryRep.coe_restrict_apply
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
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
open Matrix
open scoped InnerProductSpace
noncomputable section
open CompanionTheory CompanionTheory.D CompanionTheory.D.gk CompanionTheory.D.gk.HC
open ReciprocityTheory.ChartRestriction.DS
namespace CompanionTheory.D.gk.HC
theorem _root_.solution (hK : KFSm) : UAdm := by
  classical
  intro n ε H _ _ _ σ hσ hirr μ
  have hD := isDerivedOn_smE hσ
  set A := {v : smD ε σ | v ∈ KF ε σ ∧ IsKHWVec ε (smE ε σ) μ v} with hA
  by_cases h0 : ∀ v ∈ A, v = 0
  · have : Submodule.span ℂ A = ⊥ := Submodule.span_eq_bot.2 h0
    rw [this]; infer_instance
  push_neg at h0
  obtain ⟨v₀, hv₀A, hv₀0⟩ := h0

  have key : ∀ v ∈ A, v ≠ 0 → ∃ (hf : FiniteDimensional ℂ (Formalism.REAL.kSpan ε (smE ε σ) v))
      (hst : IsKStableSub ε (smE ε σ) (Formalism.REAL.kSpan ε (smE ε σ) v)) (w : Formalism.REAL.kSpan ε (smE ε σ) v),
      ((w : smD ε σ) = ((‖v‖⁻¹ : ℝ) : ℂ) • v) ∧ ‖w‖ = 1 ∧ Formalism.REAL.KHighest ε (resB _ hst) μ w ∧
      Formalism.REAL.kSpan ε (resB _ hst) w = ⊤ := by
    intro v hvA hv0
    obtain ⟨hf, hst⟩ := kSpan_fin_B hK hσ hirr hvA.1
    have hn : ‖v‖ ≠ 0 := norm_ne_zero_iff.2 hv0
    let w : Formalism.REAL.kSpan ε (smE ε σ) v :=
      ⟨((‖v‖⁻¹ : ℝ) : ℂ) • v, Submodule.smul_mem _ _ (Formalism.REAL.mem_compact_span_self v)⟩
    refine ⟨hf, hst, w, rfl, ?_, ⟨fun a => ?_, fun a b hab he => ?_⟩, kSpan_top_B hst w ?_ rfl⟩
    · show ‖((‖v‖⁻¹ : ℝ) : ℂ) • v‖ = 1
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ hn]
    · apply Subtype.ext
      rw [resB_apply hst rfl]
      show smE ε σ a a (((‖v‖⁻¹ : ℝ) : ℂ) • v) = _
      rw [map_smul, hvA.2.1 a, smul_comm]
      rfl
    · apply Subtype.ext
      rw [resB_apply hst he]
      show smE ε σ a b (((‖v‖⁻¹ : ℝ) : ℂ) • v) = _
      rw [map_smul, hvA.2.2 a b hab he, smul_zero]
      rfl
    · exact_mod_cast inv_ne_zero hn
  obtain ⟨hf₀, hst₀, w₀, hw₀, hw₀1, hw₀h, hw₀T⟩ := key v₀ hv₀A hv₀0
  let Sh : Submodule ℂ H := (Formalism.REAL.kSpan ε (smE ε σ) v₀).map (smD ε σ).subtype
  have hShf : FiniteDimensional ℂ Sh := Module.Finite.map (Formalism.REAL.kSpan ε (smE ε σ) v₀) _
  have hShK : Formalism.MainNotions.S.IsKStableOn ε σ Sh := by
    rintro g hg _ ⟨x, hx, rfl⟩
    obtain ⟨y, hy, hye⟩ := kStable_of_isKStableSub hσ hD (Formalism.REAL.kSpan ε (smE ε σ) v₀) hf₀ hst₀ g hg x hx
    exact ⟨y, hy, hye⟩
  have hM : Formalism.MainNotions.BridgeCPX.HCMult := CompanionTheory.HCMult.harish_chandra_multiplicity
  have hfin := hM n ε H σ hσ hirr Sh hShf hShK
  set Q := Formalism.MainNotions.BridgeCPX.eqImg (fun k : Formalism.REAL.KG ε => σ (Formalism.REAL.toMK k)) Sh
  let e₀ : (Formalism.REAL.kSpan ε (smE ε σ) v₀) ≃ₗ[ℂ] Sh := Submodule.equivMapOfInjective _ Subtype.val_injective (Formalism.REAL.kSpan ε (smE ε σ) v₀)
  have hmem : ∀ v ∈ A, (v : H) ∈ Q := by
    intro v hvA
    by_cases hv0 : v = 0
    · rw [hv0]; exact Q.zero_mem
    obtain ⟨hf, hst, w, hw, hw1, hwh, hwT⟩ := key v hvA hv0
    obtain ⟨φ, hφ, hφw⟩ := ReciprocityTheory.ChartRestriction.DS.HW.uq_exists_isometry ε (resB (Formalism.REAL.kSpan ε (smE ε σ) v₀) hst₀) (resB _ hst) μ w₀ w
      (kRel_resB hσ hst₀) (kRel_resB hσ hst) (kUnit_resB hσ hst₀) (kUnit_resB hσ hst) hw₀h hwh hw₀1 hw1 hw₀T hwT
    let Θ : Sh →ₗ[ℂ] H := (smD ε σ).subtype ∘ₗ (Formalism.REAL.kSpan ε (smE ε σ) v).subtype ∘ₗ
      (φ.toLinearEquiv : (Formalism.REAL.kSpan ε (smE ε σ) v₀) →ₗ[ℂ] _) ∘ₗ (e₀.symm : Sh →ₗ[ℂ] (Formalism.REAL.kSpan ε (smE ε σ) v₀))
    have hΘ : ∀ (a : Formalism.REAL.KG ε) (x y : Sh), (y : H) = σ (Formalism.REAL.toMK a) x →
        Θ y = σ (Formalism.REAL.toMK a) (Θ x) := by
      intro a x y hxy
      have hx : ((e₀.symm x : (Formalism.REAL.kSpan ε (smE ε σ) v₀)) : smD ε σ) = (x : H) := by
        obtain ⟨x', rfl⟩ := e₀.surjective x; simp; rfl
      have hy : ((e₀.symm y : (Formalism.REAL.kSpan ε (smE ε σ) v₀)) : smD ε σ) = (y : H) := by
        obtain ⟨y', rfl⟩ := e₀.surjective y; simp; rfl
      have := intertwiner_comm_kset (W' := Formalism.REAL.kSpan ε (smE ε σ) v) hσ hst₀ hst φ.toLinearEquiv.toLinearMap
        (fun a b hab z => hφ a b hab z) a.2 (e₀.symm x) (e₀.symm y) (by rw [hx, hy]; exact hxy)
      exact this
    have hrange : LinearMap.range Θ ≤ Q := le_sSup ⟨Θ, hΘ, rfl⟩
    refine hrange ⟨((‖v‖ : ℝ) : ℂ) • e₀ w₀, ?_⟩
    rw [map_smul]
    have h1 : Θ (e₀ w₀) = (((φ w₀ : Formalism.REAL.kSpan ε (smE ε σ) v) : smD ε σ) : H) := by
      show ((smD ε σ).subtype ((Formalism.REAL.kSpan ε (smE ε σ) v).subtype
        (φ.toLinearEquiv (e₀.symm (e₀ w₀))))) = _
      rw [LinearEquiv.symm_apply_apply]
      rfl
    rw [h1, hφw, hw]
    simp only [Submodule.coe_smul]
    rw [smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ (norm_ne_zero_iff.2 hv0), Complex.ofReal_one, one_smul]
  have hle : Submodule.span ℂ A ≤ Q.comap (smD ε σ).subtype := Submodule.span_le.2 fun v hv => hmem v hv
  have hcf : FiniteDimensional ℂ (Q.comap (smD ε σ).subtype) := by
    have e := Submodule.equivMapOfInjective (smD ε σ).subtype Subtype.val_injective (Q.comap (smD ε σ).subtype)
    have : FiniteDimensional ℂ ((Q.comap (smD ε σ).subtype).map (smD ε σ).subtype) :=
      Submodule.finiteDimensional_of_le (Submodule.map_comap_le _ _)
    exact LinearEquiv.finiteDimensional e.symm
  exact Submodule.finiteDimensional_of_le hle
end CompanionTheory.D.gk.HC
