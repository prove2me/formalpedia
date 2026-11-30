-- Prove2me | solution 1 for CompanionTheory.D.gk.HC.exists_series_A
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-30T16:44:51.971547+00:00
-- url     : https://prove2.me/submissions/f0f266ed-51f6-4fcb-9a40-f5eb2a0c74b5

import Definitions.hex_98.hex_13.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_AnalyticIntertwiners_NilpotentOfPowerTraces
import Definitions.hex_81.hex_09.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_AnalyticIntertwiners_CommutatorAdjointHolds
import Theorems.hex_ae.hex_90.Thm_CompanionTheory_D_gk_HC_entrywise_l1_norm_nonneg
import Theorems.hex_eb.hex_c7.Thm_CompanionTheory_D_gk_HC_entrywise_l1_norm_le
import Theorems.hex_74.hex_36.Thm_CompanionTheory_D_gk_admitted_FinOfPIAux_diag_apply
import Theorems.hex_8e.hex_e0.Thm_CompanionTheory_D_gk_admitted_word_cons
import Theorems.hex_23.hex_e6.Thm_CompanionTheory_D_gk_admitted_word_nil
import Theorems.hex_6e.hex_b8.Thm_CompanionTheory_LimBd_URep_UnitaryRep_IsEquivalent_trans
import Theorems.hex_91.hex_c3.Thm_CompanionTheory_LimBd_URep_UnitaryRep_coe_restrict_apply
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_89.hex_a6.Thm_Formalism_IndefR_Lift_IsAdjOf_unique
import Theorems.hex_20.hex_f5.Thm_Formalism_IndefR_Lift_IsBu_unique
import Theorems.hex_f3.hex_37.Thm_Formalism_IndefR_Lift_IsIo_unique
import Theorems.hex_67.hex_a5.Thm_Formalism_IndefR_Lift_IsKap_unique
import Theorems.hex_2c.hex_cd.Thm_Formalism_IndefR_Lift_IsLamP_unique
import Theorems.hex_f3.hex_0f.Thm_Formalism_IndefR_Lift_IsThetaP_unique
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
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
import Theorems.hex_10.hex_be.Thm_ReciprocityTheory_ChartRestriction_DS_SmDerA_actM_add
import Theorems.hex_b2.hex_8e.Thm_ReciprocityTheory_ChartRestriction_DS_SmDerA_actM_smul
import Theorems.hex_57.hex_bc.Thm_ReciprocityTheory_ChartRestriction_DS_UnitaryGroupOfForm_actM_add
import Theorems.hex_e0.hex_3c.Thm_ReciprocityTheory_ChartRestriction_DS_UnitaryGroupOfForm_actM_smul
import Theorems.hex_72.hex_1d.Thm_ReciprocityTheory_ChartRestriction_DS_exp_zero_smul
import Theorems.hex_4a.hex_fe.Thm_ReciprocityTheory_ChartRestriction_DS_hasSum_orbit_of_bound
import Theorems.hex_1d.hex_d7.Thm_ReciprocityTheory_ChartRestriction_DS_isDerivedOn_smE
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
attribute [local simp] CompanionTheory.D.gk.admitted.FinOfPIAux.diag_apply
attribute [local simp] CompanionTheory.D.gk.admitted.word_cons
attribute [local simp] CompanionTheory.D.gk.admitted.word_nil
attribute [local simp] CompanionTheory.LimBd.URep.UnitaryRep.coe_restrict_apply
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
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
open Matrix Topology Filter
open scoped InnerProductSpace NNReal ENNReal
noncomputable section
open CompanionTheory CompanionTheory.D CompanionTheory.D.gk CompanionTheory.D.gk.HC
open ReciprocityTheory.ChartRestriction.DS
variable {n : ℕ} {ε : Fin n → Bool}
namespace CompanionTheory.D.gk.HC
theorem _root_.solution {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)} (hσ : Formalism.MainNotions.S.IsURepOn (Formalism.MainNotions.S.UJset ε) σ) (v : smD ε σ)
    {C : ℝ} (hC : 0 < C) (hb : ∀ W : List (Matrix (Fin n) (Fin n) ℂ),
      ‖((wd ε σ W v : smD ε σ) : H)‖ ≤ C ^ (W.length + 1) * W.length.factorial * (W.map l1).prod) :
    ∃ Φ : (Fin n → Fin n → ℂ) → H, AnalyticAt ℝ Φ 0 ∧
      ∀ᶠ Y in 𝓝 (0 : Fin n → Fin n → ℂ), inG ε (Matrix.of Y) → Φ Y = σ (NormedSpace.exp (Matrix.of Y)) v := by
  let act : (Fin n → Fin n → ℂ) →ₗ[ℂ] Module.End ℂ (smD ε σ) :=
    { toFun := fun Y => actM (smE ε σ) (Matrix.of Y)
      map_add' := fun X Y => SmDerA.actM_add _ (Matrix.of X) (Matrix.of Y)
      map_smul' := fun c X => SmDerA.actM_smul _ c (Matrix.of X) }
  let ev : Module.End ℂ (smD ε σ) →ₗ[ℂ] H := (smD ε σ).subtype ∘ₗ LinearMap.applyₗ v
  let q : ∀ m : ℕ, MultilinearMap ℂ (fun _ : Fin m => Fin n → Fin n → ℂ) H := fun m =>
    ((m.factorial : ℂ)⁻¹) • ev.compMultilinearMap
      ((MultilinearMap.mkPiAlgebraFin ℂ m (Module.End ℂ (smD ε σ))).compLinearMap fun _ => act)
  have hq : ∀ m (Y : Fin m → Fin n → Fin n → ℂ), q m Y =
      ((m.factorial : ℂ)⁻¹) • ((wd ε σ (List.ofFn fun i => Matrix.of (Y i)) v : smD ε σ) : H) := fun m Y => by
    simp only [q, wd, List.map_ofFn, _root_.smul_apply, LinearMap.compMultilinearMap_apply,
      MultilinearMap.compLinearMap_apply, MultilinearMap.mkPiAlgebraFin_apply]
    rfl
  have hqb : ∀ m (Y : Fin m → Fin n → Fin n → ℂ), ‖q m Y‖ ≤ C ^ (m + 1) * ((n : ℝ) ^ 2) ^ m * ∏ i, ‖Y i‖ := by
    intro m Y
    have h := hb (List.ofFn fun i => Matrix.of (Y i))
    rw [List.length_ofFn, List.map_ofFn, List.prod_ofFn] at h
    have hf : (0 : ℝ) < m.factorial := by exact_mod_cast m.factorial_pos
    rw [hq, norm_smul, norm_inv, Complex.norm_natCast, inv_mul_le_iff₀ hf]
    refine h.trans ?_
    have h2 : ∏ i, (l1 ∘ fun i => Matrix.of (Y i)) i ≤ ((n : ℝ) ^ 2) ^ m * ∏ i, ‖Y i‖ := by
      refine (Finset.prod_le_prod (fun i _ => entrywise_l1_norm_nonneg _) fun i _ => entrywise_l1_norm_le (Y i)).trans (le_of_eq ?_)
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    refine (mul_le_mul_of_nonneg_left h2 (by positivity)).trans (le_of_eq (by ring))
  let p : FormalMultilinearSeries ℂ (Fin n → Fin n → ℂ) H := fun m => (q m).mkContinuous _ (hqb m)
  let r : ℝ≥0 := ⟨(C * ((n : ℝ) ^ 2 + 1))⁻¹, by positivity⟩
  have hr : (r : ℝ) = (C * ((n : ℝ) ^ 2 + 1))⁻¹ := rfl
  have hrad : (r : ℝ≥0∞) ≤ p.radius := p.le_radius_of_bound C fun m => by
    refine (mul_le_mul_of_nonneg_right ((q m).mkContinuous_norm_le (by positivity) (hqb m)) (by positivity)).trans ?_
    have h1 : C * (n : ℝ) ^ 2 * r ≤ 1 := by
      rw [hr, ← div_eq_mul_inv, div_le_one (by positivity)]
      nlinarith
    calc C ^ (m + 1) * ((n : ℝ) ^ 2) ^ m * (r : ℝ) ^ m = C * (C * (n : ℝ) ^ 2 * r) ^ m := by ring
      _ ≤ C * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ (by positivity) h1) hC.le
      _ = C := mul_one C
  have hpos : 0 < p.radius := lt_of_lt_of_le (by
    rw [ENNReal.coe_pos, ← NNReal.coe_pos, hr]; positivity) hrad
  have hP := (p.hasFPowerSeriesOnBall hpos).hasFPowerSeriesAt
  refine ⟨p.sum, hP.analyticAt.restrictScalars, ?_⟩
  filter_upwards [hP.eventually_hasSum, Metric.ball_mem_nhds 0 (show (0 : ℝ) < r by rw [hr]; positivity)]
    with Y hY hYr hG
  rw [mem_ball_zero_iff, hr] at hYr
  have hlt : C * l1 (Matrix.of Y) < 1 := by
    have h1 := entrywise_l1_norm_le Y
    have h2 : C * ((n : ℝ) ^ 2 + 1) * ‖Y‖ < 1 := by
      rwa [← one_div, lt_div_iff₀' (by positivity)] at hYr
    nlinarith [mul_le_mul_of_nonneg_left h1 hC.le, mul_nonneg hC.le (norm_nonneg Y)]
  have hpow : ∀ m, wd ε σ (List.replicate m (Matrix.of Y)) = actM (smE ε σ) (Matrix.of Y) ^ m := fun m => by
    rw [wd, List.map_replicate, List.prod_replicate]
  have hs := hasSum_orbit_of_bound hσ (isDerivedOn_smE hσ) hG v
    (fun m => C ^ (m + 1) * m.factorial * l1 (Matrix.of Y) ^ m)
    (fun m => by
      have := hb (List.replicate m (Matrix.of Y))
      rwa [hpow, List.length_replicate, List.map_replicate, List.prod_replicate] at this) 0 1
    (((summable_geometric_of_lt_one (mul_nonneg hC.le (entrywise_l1_norm_nonneg _)) hlt).mul_left C).congr fun m => by
      have hf : (m.factorial : ℝ) ≠ 0 := by exact_mod_cast m.factorial_ne_zero
      simp only [sub_zero, abs_one, one_pow]
      field_simp
      ring)
  rw [zero_add] at hY
  rw [Complex.ofReal_one, one_smul, exp_zero_smul, hσ.1.1] at hs
  refine hY.unique ?_
  convert hs using 2 with m
  show q m _ = _
  rw [hq, List.ofFn_const, hpow]
  simp
end CompanionTheory.D.gk.HC
