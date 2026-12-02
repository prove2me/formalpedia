-- Prove2me | solution 1 for GlobalTheory.LoopC.CovTerm.covolume_term
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-02T18:23:57.121148+00:00
-- url     : https://prove2.me/submissions/426eb575-1af1-4da8-9d16-b24ae1502e35

import Mathlib
import Definitions.hex_70.hex_37.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_RowMinor
import Definitions.hex_cb.hex_70.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_OfRoots
import Definitions.hex_a2.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GramUnipotentStabilizerBruhatCellConjRoot
import Definitions.hex_40.hex_68.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CovolumeCongruenceStabiliser
import Definitions.hex_a3.hex_83.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CoveringOHolds
import Definitions.hex_58.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsUniquePlace
import Definitions.hex_81.hex_35.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CongruenceStabUFromIntegralUnipotentIsometryStatement
import Definitions.hex_fa.hex_2e.Def_Formalism_FlagUnipotentLattices_CardSubgroupsOfIndexLe
import Definitions.hex_a5.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CovolumeIntegralUnipotentStabilizerOfTerm
import Theorems.hex_1b.hex_c3.Thm_GlobalTheory_LoopC_CovTerm_one_le_prod0
import Theorems.hex_95.hex_51.Thm_GlobalTheory_LoopC_CovTerm_one_le_PiZ
import Theorems.hex_ea.hex_6f.Thm_GlobalTheory_LoopC_CovTerm_cov_lead
import Theorems.hex_83.hex_1a.Thm_GlobalTheory_LoopC_CovTerm_num
import Theorems.hex_eb.hex_3c.Thm_GlobalTheory_LoopC_CovTerm_norm_lead_zhatOM
import Theorems.hex_5d.hex_b6.Thm_GlobalTheory_LoopC_CovTerm_sign_stab
import Theorems.hex_a6.hex_14.Thm_GlobalTheory_LoopC_CovTerm_frame_mem
import Theorems.hex_fb.hex_da.Thm_GlobalTheory_LoopC_CovTerm_zhat_int
import Theorems.hex_05.hex_7e.Thm_GlobalTheory_LoopC_CovTerm_PiZ_le
import Theorems.hex_07.hex_97.Thm_GlobalTheory_LoopC_CovTerm_ideal_bound
import Theorems.hex_83.hex_aa.Thm_Formalism_FrobeniusOrbits_DiscrB_rdE
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_f5.hex_07.Thm_Formalism_L2_Pj_MuVal_norm
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_6d.hex_d8.Thm_GlobalTheory_LoopV_Cover_Deep_trans
import Theorems.hex_46.hex_8d.Thm_GlobalTheory_SA_IsComp_congr
import Theorems.hex_ba.hex_e1.Thm_GlobalTheory_SA_IsPairMap_congr
import Theorems.hex_bc.hex_49.Thm_GlobalTheory_SA_IsSig_congr
import Theorems.hex_9e.hex_cf.Thm_GlobalTheory_T_congruence_stabU_from_integral_unipotent_isometry
import Theorems.hex_36.hex_2b.Thm_GlobalTheory_coveringO_holds
import Theorems.hex_78.hex_ef.Thm_GlobalTheory_real_places_facts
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
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk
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
open NumberField Module Matrix Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt GlobalTheory.LoopC
open scoped ENNReal Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.LoopC GlobalTheory.LoopC.CovTerm
namespace GlobalTheory.LoopC.CovTerm
theorem _root_.solution : ∀ Cg cb Cu cT CT C0 A : ℝ, ∃ C : ℝ, 1 ≤ C ∧ ∀ (D : D7) (large₂ : SizeData₂ D) (u u' : D.what₂.Word) (C' Cl : ℝ), 1 ≤ Cl → Hyp D large₂ u u' C' Cl Cg cb Cu cT CT C0 A → ∀ (F0 : Fb D u) (Λ : LatV D), IsBase D u F0 → IsRowLat D F0 Λ → ∀ F' : FlagU D u', IsTermF D Λ (lf D F0) F' → ∀ (p : Point D.host.E (D.R.rS + 1)) (L U : GramM D), IsLoUni L → IsUpUni U → ZhatOM (ZhatL (lf D F0) F') = L * ptMat p * U → ∃ Ω : Set (D.what₂.Tau → GlobalTheory.LoopV.roots (ptMat p) → ℂ), MeasurableSet Ω ∧ MeasureTheory.volume Ω * ENNReal.ofReal (D.host.rdE ^ (2 * D.R.f * (D.R.rS + 1) ^ 3)) ≤ ENNReal.ofReal (HHZ D large₂.sc.b C (ZhatL (lf D F0) F') ^ (C * (D.R.rS : ℝ) ^ 2)) ∧ ∀ c : D.what₂.Tau → GlobalTheory.LoopV.roots (ptMat p) → ℂ, ∃ n ∈ NLam Λ (lf D F0) ∩ NLam Λ F', ∃ a : GramM D, (∀ j : Fin (D.R.rS + 1), n (frame F' j) = ∑ i : Fin (D.R.rS + 1), ((-1) ^ (i.val + j.val) * a i j) • frame F' i) ∧ (fun τ (q : GlobalTheory.LoopV.roots (ptMat p)) => ((U * a * U⁻¹).map (embS D τ) * GlobalTheory.LoopV.ofRoots (GlobalTheory.LoopV.roots (ptMat p)) (c τ) : Matrix (Fin (D.R.rS + 1)) (Fin (D.R.rS + 1)) ℂ) q.1.1 q.1.2) ∈ Ω := by
  intro Cg cb Cu cT CT C0 A
  refine ⟨((⌈CT⌉₊ + 20 : ℕ) : ℝ), by exact_mod_cast (by omega : 1 ≤ ⌈CT⌉₊ + 20), ?_⟩
  intro D large₂ u u' C' Cl hCl hH F0 Λ hF0 hΛ F' hF' p L U hL hU hZ
  obtain ⟨hc, hfE, -, hm, hrd1, hs, hnorm, -, -, hw⟩ := GlobalTheory.real_places_facts D
  obtain ⟨⟨hS0, -⟩, hSt, -⟩ := hH
  obtain ⟨-, -, hmf, -, hlf, -, -, -, -, -, hlrd, -, -, -, -, -, -, -, -, -, -, -, hT, -⟩ := hS0
  obtain ⟨I, hI, hNI, hcong⟩ := GlobalTheory.T.congruence_stabU_from_integral_unipotent_isometry D u u' F0 Λ hSt hF0 hΛ F' hF'
  have hr : 1 ≤ D.R.rS := hSt.1
  have hL1 : 1 ≤ large₂.sc.L := Real.one_le_rpow large₂.sc.one_lt_alt.le large₂.sc.eps_pos.le
  have hbe : Real.exp 1 ≤ large₂.sc.b := Real.exp_le_exp.2 hL1
  have hb : 2 ≤ large₂.sc.b := le_trans (by linarith [Real.add_one_le_exp (1 : ℝ)]) hbe
  have hb1 : 1 ≤ large₂.sc.b := by linarith
  have hrd : D.host.rdE ≤ large₂.sc.b :=
    (Real.log_le_iff_le_exp (by linarith)).1 (hlrd.trans (div_le_self (by linarith) hCl))
  have hf1 : 1 ≤ D.R.f := le_trans (Nat.one_le_pow _ _ (by omega)) hmf
  have hf1' : (1 : ℝ) ≤ D.R.f := by exact_mod_cast hf1
  have hr' : (1 : ℝ) ≤ D.R.rS := by exact_mod_cast hr
  have hf : (D.R.f : ℝ) ≤ large₂.sc.b ^ D.R.rS := by
    have h1 : Real.sqrt D.R.rS ≤ D.R.rS := Real.sqrt_le_iff.2 ⟨by linarith, by nlinarith⟩
    have h2 := (Real.log_le_iff_le_exp (by linarith)).1 (hlf.trans h1)
    rw [← Real.exp_one_pow] at h2
    exact h2.trans (by gcongr)
  set ρ : ℝ := Real.sqrt (finrank ℚ D.host.E) * D.host.rdE with hρ
  have hs1 : 1 ≤ Real.sqrt (finrank ℚ D.host.E) := by
    rw [hfE]; refine Real.one_le_sqrt.2 ?_; push_cast; linarith
  have hρ1 : 1 ≤ ρ := one_le_mul_of_one_le_of_one_le hs1 hrd1
  have hρb : ρ ≤ large₂.sc.b ^ (2 * (D.R.rS + 1)) := by
    have h1 : Real.sqrt (finrank ℚ D.host.E) ≤ 2 * D.R.f := by
      rw [hfE]; push_cast
      exact Real.sqrt_le_iff.2 ⟨by linarith, by nlinarith⟩
    calc ρ ≤ (large₂.sc.b * large₂.sc.b ^ D.R.rS) * large₂.sc.b :=
          mul_le_mul (h1.trans (by gcongr)) hrd (by linarith) (by positivity)
      _ = large₂.sc.b ^ (D.R.rS + 2) := by ring
      _ ≤ _ := pow_le_pow_right₀ hb1 (by omega)
  have hcx : ∀ w : InfinitePlace D.host.E, w.IsComplex := by
    have h1 : Fintype.card (InfinitePlace D.host.E) = D.R.f := by
      rw [← hc]
      exact (Fintype.card_of_bijective ((Function.bijective_iff_existsUnique _).2 hw)).symm
    have h2 := InfinitePlace.card_add_two_mul_card_eq_rank D.host.E
    have h3 := InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces D.host.E
    have h4 : InfinitePlace.nrRealPlaces D.host.E = 0 := by omega
    intro w
    rw [← InfinitePlace.not_isReal_iff_isComplex]
    intro hw'
    exact (Fintype.card_eq_zero_iff.1 h4).elim ⟨w, hw'⟩
  have hcov : ∀ x : D.host.E, ∃ o : 𝓞 D.host.E, ∀ v, ‖embS D v (x + o)‖ ≤ ρ := by
    intro x
    obtain ⟨a, ha⟩ := GlobalTheory.coveringO_holds D.host.E hcx (fun w => w.embedding x)
    refine ⟨-a, fun v => ?_⟩
    have := ha (InfinitePlace.mk (embS D v))
    rw [← map_sub, InfinitePlace.norm_embedding_eq, InfinitePlace.apply] at this
    have e : x + ((-a : 𝓞 D.host.E) : D.host.E) = x - a := by simp [sub_eq_add_neg]
    rw [e]; exact this
  have hN : ∀ o : 𝓞 D.host.E, o ≠ 0 → 1 ≤ ∏ v, ‖embS D v o‖ := by
    intro o ho
    have h1 := hnorm o
    rw [Finset.prod_pow, ← Algebra.coe_norm_int] at h1
    have h2 : Algebra.norm ℤ o ≠ 0 := Algebra.norm_ne_zero_iff.2 ho
    have h3 : (1 : ℝ) ≤ |((Algebra.norm ℤ o : ℤ) : ℝ)| := by exact_mod_cast Int.one_le_abs h2
    refine (one_le_sq_iff₀ (Finset.prod_nonneg fun _ _ => norm_nonneg _)).1 ?_
    rw [h1]; simpa using h3
  have hint : GlobalTheory.LoopV.EntIn ⊤ (L * ptMat p * U) := by
    rw [← hZ]
    exact zhat_int D Λ _ _ hΛ.2.1.2.1 (frame_mem D Λ _ hΛ.2.1.2.2.1 hΛ.2.2)
      (frame_mem D Λ _ hF'.1.1 hF'.2.2)
  obtain ⟨Ω, hΩm, hΩv, hΩc⟩ := cov_lead (embS D) L U p I ρ hs hw (by rw [hc, hfE]) hL hU hint hI hρ1 hcov hN
  refine ⟨Ω, hΩm, ?_, fun c => ?_⟩
  · have hPi : PiZ (embS D) (L * ptMat p * U) = PiZ (embS D) (ZhatL (lf D F0) F') := by
      rw [← hZ]; unfold PiZ; simp only [norm_lead_zhatOM]
    rw [hPi, hc] at hΩv
    refine (mul_le_mul_left hΩv _).trans ?_
    rw [← ENNReal.ofReal_mul' (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hTb : ∀ w, (Tu D w : ℝ) ≤ large₂.sc.b ^ (⌈CT⌉₊ * (2 * (D.R.rS + 1))) := by
      intro w
      refine (hT w).2.trans ?_
      rw [← Real.rpow_natCast]
      refine Real.rpow_le_rpow_of_exponent_le hb1 ?_
      rw [hm]; push_cast
      have := Nat.le_ceil CT
      nlinarith
    have hY : 1 + (Tu D u : ℝ) * Tu D u' ≤ large₂.sc.b ^ ((1 + 4 * ⌈CT⌉₊) * (D.R.rS + 1)) := by
      have a1 := hTb u
      have a2 := hTb u'
      set X := large₂.sc.b ^ (⌈CT⌉₊ * (2 * (D.R.rS + 1))) with hX
      have hX1 : 1 ≤ X := one_le_pow₀ hb1
      have a3 : (Tu D u : ℝ) * Tu D u' ≤ X * X := by gcongr
      have a4 : large₂.sc.b ≤ large₂.sc.b ^ (D.R.rS + 1) := le_self_pow₀ hb1 (by omega)
      calc _ ≤ 2 * (X * X) := by nlinarith
        _ ≤ large₂.sc.b ^ (D.R.rS + 1) * (X * X) := by gcongr; linarith
        _ = _ := by rw [hX]; ring
    have hd : |(NumberField.discr D.host.E : ℝ)| ^ (1 / 2 : ℝ) ≤ large₂.sc.b ^ D.R.f := by
      have : |(NumberField.discr D.host.E : ℝ)| ^ (1 / 2 : ℝ) = D.host.rdE ^ D.R.f := by
        unfold Host.rdE
        rw [← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg _), hfE]
        congr 1; push_cast; field_simp
      rw [this]; gcongr
    have hS : 1 ≤ sizeZ D large₂.sc.b ((⌈CT⌉₊ + 20 : ℕ) : ℝ) (ZhatL (lf D F0) F') :=
      one_le_prod0 fun _ _ => one_le_prod0 fun _ _ => le_max_left _ _
    have key := num large₂.sc.b D.host.rdE ρ _ _ _ (Ideal.absNorm I : ℝ) (D.R.rS + 1) D.R.f D.R.rS ⌈CT⌉₊ _ hb rfl hr rfl
      (by linarith) hrd (by positivity) hd (by linarith) hρb (by positivity)
      (hNI.trans ((ideal_bound D _ F' hr _ hY)))
      (zero_le_one.trans (one_le_PiZ _ _)) (PiZ_le D _ _ hb1 hrd _) hS
    refine key.trans (le_of_eq ?_)
    unfold HHZ
    rw [hm, show 2 * D.R.rS + 2 = 2 * (D.R.rS + 1) by ring]
    norm_cast
  · obtain ⟨a, ha, hai, hΩ⟩ := hΩc c
    rw [← hZ] at ha
    obtain ⟨n, hn, hn'⟩ := hcong _ (sign_stab ha) (by
      intro i j
      obtain ⟨o, ho, ho'⟩ := hai i j
      refine ⟨(-1) ^ (i.val + j.val) * o, I.mul_mem_left _ ho, ?_⟩
      by_cases h : i = j
      · subst h
        simp [ho', ← two_mul, pow_mul]
      · simp [ho', Matrix.one_apply_ne h])
    exact ⟨n, hn, a, hn', hΩ⟩
end GlobalTheory.LoopC.CovTerm
