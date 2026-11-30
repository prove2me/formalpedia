-- Prove2me | solution 1 for GlobalTheory.SobolevBound.cube_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T06:24:28.839217+00:00
-- url     : https://prove2.me/submissions/7cf80cdb-a0d7-490a-8f72-62c8810108e9

import Mathlib
import Definitions.hex_ba.hex_eb.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_ConvolutionSmoothL2
import Definitions.hex_6f.hex_01.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsProjOnOne
import Definitions.hex_70.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MeasureLeCardMul
import Definitions.hex_fe.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsOrthonormalBasis
import Definitions.hex_e3.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SobolevIteratedOneParameterSubgroups
import Definitions.hex_bf.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LintegralProductExpChartAllRealPlacesLeStatement
import Definitions.hex_1e.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ContinuousRepresentativePropertiesStatement
import Definitions.hex_8f.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LintegralTranslateLeMultiplicityFundamentalStatement
import Definitions.hex_a6.hex_20.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MeasurePreservingReindex
import Theorems.hex_ba.hex_11.Thm_GlobalTheory_SobolevBound_prod_ofFn_block
import Theorems.hex_c6.hex_4d.Thm_GlobalTheory_SobolevBound_measurePreserving_reindex
import Theorems.hex_31.hex_c9.Thm_GlobalTheory_SobolevBound_gauge_pos
import Theorems.hex_99.hex_f4.Thm_GlobalTheory_SobolevBound_onePar_spec
import Theorems.hex_3e.hex_79.Thm_Formalism_FrobeniusOrbits_SplitK_fund
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_99.hex_db.Thm_Formalism_GradedWeylDivisibility_CoeffHom_pow
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_24.hex_bf.Thm_GlobalTheory_CongIndex_measure_Kset_le
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_04.hex_cd.Thm_GlobalTheory_IndefiniteRowSideFullHecke_OrthonormalPlaceBasis_uMat_expU
import Theorems.hex_ac.hex_c1.Thm_GlobalTheory_T_continuous_representative_properties
import Theorems.hex_e8.hex_2a.Thm_GlobalTheory_T_lintegral_productExpChart_allRealPlaces_le
import Theorems.hex_f7.hex_e0.Thm_GlobalTheory_T_lintegral_translate_le_multiplicity_fundamental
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
attribute [local simp] GlobalTheory.IndefiniteRowSideFullHecke.OrthonormalPlaceBasis.uMat_expU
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
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Count GlobalTheory.Dec GlobalTheory.Deep GlobalTheory.IndefiniteRowSideFullHecke.OrthonormalPlaceBasis
open scoped InnerProductSpace ContDiff
open GlobalTheory GlobalTheory.SobolevBound
namespace GlobalTheory.SobolevBound
theorem _root_.solution (B : RowsAut) (c : InfinitePlace B.I.F → ℝ) (s : ℝ) {m : ℕ} (e : Fin m ≃ InfinitePlace B.I.F)
    (E : ∀ v, Fin (B.I.n ^ 2) → gLie (B.I.ε v)) (hn : 1 ≤ B.I.n) (hg : 1 ≤ B.g)
    (hc : ∀ v, IsGauge (B.I.ε v) (c v))
    (hE : ∀ v i j, (((E v i).1 * (E v j).1ᴴ).trace).re = if i = j then 1 else 0)
    (hs : 0 < s) (h3 : 12 * (B.I.n : ℝ) ^ 3 * s ≤ 1) (h5 : 8 * (B.I.n : ℝ) ^ 5 * s ≤ 1)
    (F : B.I.L2 B.μf B.fund) (φ : B.I.GA → ℂ) (hφ : IsContRep B F φ)
    (hk : ∀ k ∈ B.I.Kg B.g, ∀ y, φ (y * (1, k)) = φ y) (y : B.I.GA) :
    ∫ t in Set.pi Set.univ (fun _ : Fin (m * B.I.n ^ 2) => Set.Icc (0 : ℝ) s),
      ‖φ (y * (List.ofFn fun l => onePar B (atPlace B (e l.divNat) (E _ l.modNat)) (t l)).prod)‖ ^ 2 ≤
      (Real.exp B.I.f * (1 + 4 * Real.sqrt B.I.n / tau1 B.I y ^ 2) ^ (2 * (B.I.n ^ 2 * B.I.f)) * (∏ v, c v) /
        (B.μf (B.I.Kg B.g)).toReal) * ‖F‖ ^ 2 := by
  classical
  set Pr : (Fin (m * B.I.n ^ 2) → ℝ) → B.I.GA := fun t =>
    (List.ofFn fun l => onePar B (atPlace B (e l.divNat) (E _ l.modNat)) (t l)).prod with hPr
  have hPc : Continuous Pr := by
    simp only [hPr, List.ofFn_eq_map]
    exact continuous_list_prod _ fun l _ => (onePar_spec B _).1.comp (continuous_apply l)
  have hP2 : ∀ t, (Pr t).2 = 1 := by
    intro t
    have := map_list_prod (MonoidHom.snd B.I.Ginf B.I.Gf)
      (List.ofFn fun l => onePar B (atPlace B (e l.divNat) (E _ l.modNat)) (t l))
    refine this.trans (List.prod_eq_one fun x hx => ?_)
    rw [List.map_ofFn] at hx
    obtain ⟨j, rfl⟩ := (List.mem_ofFn' _ _).1 hx
    rfl
  let ee : Fin (m * B.I.n ^ 2) ≃ InfinitePlace B.I.F × Fin (B.I.n ^ 2) :=
    finProdFinEquiv.symm.trans (e.prodCongr (Equiv.refl _))
  let ψ : (InfinitePlace B.I.F → Fin (B.I.n ^ 2) → ℝ) → (Fin (m * B.I.n ^ 2) → ℝ) :=
    fun t l => t (ee l).1 (ee l).2
  have hψ : MeasurePreserving ψ volume volume := measurePreserving_reindex ee
  have hΘ : ∀ t v, uMat ((Pr (ψ t)).1 v) =
      (List.ofFn fun i => NormedSpace.exp ((t v i : ℂ) • (E v i).1)).prod := by
    intro t v
    have := map_list_prod (matAt B.I v)
      (List.ofFn fun l => onePar B (atPlace B (e l.divNat) (E _ l.modNat)) (ψ t l))
    refine this.trans ?_
    rw [List.map_ofFn]
    obtain ⟨a, rfl⟩ := e.surjective v
    refine (prod_ofFn_block (fun i j => matAt B.I (e a) (onePar B (atPlace B (e i) (E _ j)) (t (e i) j))) a ?_).trans ?_
    · intro i hi j
      have : e a ≠ e i := fun h => hi (e.injective h).symm
      simp [matAt, onePar, atPlace, Pi.single_eq_of_ne this]
    · congr 2
      funext j
      simp [matAt, onePar, atPlace]
  obtain ⟨S, hSm, hSd, hSi⟩ := GlobalTheory.T.lintegral_productExpChart_allRealPlaces_le B.I c s (fun v i => (E v i).1) (fun t => (Pr (ψ t)).1) hc
    (fun v i => (E v i).2) hE hs h3 h5 hΘ
  have hΦm : Measurable fun x => ‖φ x‖ₑ ^ 2 := (hφ.1.measurable.enorm.pow_const 2)
  have hU := GlobalTheory.T.lintegral_translate_le_multiplicity_fundamental B S y (fun x => ‖φ x‖ₑ ^ 2) hn hg hSm hSd hΦm
    (fun γ hγ z => by simp only [hφ.2.1 γ hγ z]) (fun k hk' z => by simp only [hk k hk' z])
  rw [((GlobalTheory.T.continuous_representative_properties B).2.2.2 F φ hφ).2] at hU
  have hJ := hSi (fun a => ‖φ (y * (a, 1))‖ₑ ^ 2)
    (hΦm.comp (continuous_const.mul (continuous_id.prodMk continuous_const)).measurable)
  obtain ⟨-, hK0, hK1⟩ := GlobalTheory.CongIndex.measure_Kset_le B.I B.μf B.g hg
  have hK2 : B.μf (B.I.Kg B.g) ≠ ⊤ := ((measure_mono fun x hx => hx.1).trans_lt hK1).ne
  have hK3 : 0 < (B.μf (B.I.Kg B.g)).toReal := ENNReal.toReal_pos hK0.ne' hK2
  have hcp : 0 ≤ ∏ v, c v := Finset.prod_nonneg fun v _ => (gauge_pos (hc v)).le
  have hM : 0 ≤ (1 + 4 * Real.sqrt B.I.n / tau1 B.I y ^ 2) ^ (2 * (B.I.n ^ 2 * B.I.f)) := by positivity
  set M := (1 + 4 * Real.sqrt B.I.n / tau1 B.I y ^ 2) ^ (2 * (B.I.n ^ 2 * B.I.f))
  have hcont : Continuous fun t => φ (y * Pr t) := hφ.1.comp (continuous_const.mul hPc)
  have hpre : ψ ⁻¹' Set.pi Set.univ (fun _ => Set.Icc (0 : ℝ) s) =
      Set.pi Set.univ (fun _ => Set.pi Set.univ fun _ => Set.Icc (0 : ℝ) s) := by
    ext t
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_imp_iff, ψ]
    constructor
    · intro h v j
      simpa using h (ee.symm (v, j))
    · intro h l
      exact h _ _
  have hL : ∫⁻ t in Set.pi Set.univ (fun _ : Fin (m * B.I.n ^ 2) => Set.Icc (0 : ℝ) s), ‖φ (y * Pr t)‖ₑ ^ 2 ≤
      ENNReal.ofReal (Real.exp B.I.f * ∏ v, c v) * ∫⁻ a in S, ‖φ (y * (a, 1))‖ₑ ^ 2 ∂(muInf B.I) := by
    rw [← hψ.setLIntegral_comp_preimage (MeasurableSet.univ_pi fun _ => measurableSet_Icc)
      (hcont.measurable.enorm.pow_const 2), hpre]
    refine le_of_eq_of_le ?_ hJ
    congr 1
    funext t
    rw [← hP2 (ψ t)]
  have hI : ∫⁻ a in S, ‖φ (y * (a, 1))‖ₑ ^ 2 ∂(muInf B.I) ≤
      ENNReal.ofReal (M * ‖F‖ ^ 2 / (B.μf (B.I.Kg B.g)).toReal) := by
    rw [ENNReal.ofReal_div_of_pos hK3, ENNReal.ofReal_toReal hK2, ENNReal.ofReal_mul hM,
      ENNReal.le_div_iff_mul_le (Or.inl hK0.ne') (Or.inl hK2), mul_comm]
    exact hU
  show ∫ t in _, ‖φ (y * Pr t)‖ ^ 2 ≤ _
  rw [integral_eq_lintegral_of_nonneg_ae (f := fun t => ‖φ (y * Pr t)‖ ^ 2) (Filter.Eventually.of_forall fun t => by positivity)
    (hcont.norm.pow 2).aestronglyMeasurable]
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
  simp only [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm_eq_enorm]
  refine hL.trans ((mul_le_mul_right hI _).trans (le_of_eq ?_))
  rw [← ENNReal.ofReal_mul (by positivity)]
  congr 1
  ring
end GlobalTheory.SobolevBound
