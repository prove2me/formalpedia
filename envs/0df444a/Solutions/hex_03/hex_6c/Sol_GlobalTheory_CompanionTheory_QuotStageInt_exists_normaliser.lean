-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.QuotStageInt.exists_normaliser
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T00:03:44.607955+00:00
-- url     : https://prove2.me/submissions/9164674d-a214-4d37-84cb-3378d681cb42

import Mathlib
import Definitions.hex_0a.hex_5b.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_QuotientVanishing_NonEllFlag
import Definitions.hex_e1.hex_8c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LintegralTsumEnormNeTop
import Definitions.hex_b7.hex_70.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EnormOfRealToRealLe
import Theorems.hex_2f.hex_9f.Thm_GlobalTheory_CompanionTheory_QuotStageInt_exists_open_cover
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_b9.hex_84.Thm_Formalism_L2_Host_HChar_IsUnitary_inv
import Theorems.hex_05.hex_47.Thm_Formalism_L2_Host_HChar_IsUnitary_mul
import Theorems.hex_6d.hex_1a.Thm_Formalism_L2_Host_HChar_LevelLe_inv
import Theorems.hex_2a.hex_12.Thm_Formalism_L2_Host_HChar_LevelLe_mul
import Theorems.hex_b4.hex_c8.Thm_Formalism_L2_Host_HChar_ResEta_mul
import Theorems.hex_9d.hex_77.Thm_Formalism_L2_Host_HChar_TrivOn_inv
import Theorems.hex_a8.hex_18.Thm_Formalism_L2_Host_HChar_TrivOn_mul
import Theorems.hex_e5.hex_e8.Thm_Formalism_L2_Host_HChar_UnrAt_inv
import Theorems.hex_e3.hex_0d.Thm_Formalism_L2_Host_HChar_UnrAt_mul
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_52.hex_c9.Thm_GlobalTheory_CMVal_coe_latticeSub
import Theorems.hex_e2.hex_c2.Thm_GlobalTheory_CuspRep_lie_apply
import Theorems.hex_29.hex_89.Thm_GlobalTheory_LGrp_checkFun_apply
import Theorems.hex_c8.hex_ac.Thm_GlobalTheory_LGrp_checkFun_checkFun
import Theorems.hex_d1.hex_ea.Thm_GlobalTheory_LGrp_lFactor_singleton
import Theorems.hex_66.hex_1f.Thm_GlobalTheory_LGrp_lFactor_zero
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_b2.hex_34.Thm_GlobalTheory_SmGL_IsSmoothChar_inv
import Theorems.hex_f1.hex_6f.Thm_GlobalTheory_SmGL_IsSmoothChar_mul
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
import Theorems.hex_a1.hex_9b.Thm_Reformulated_TransposeInverseTheory_coe_transposeInv
import Theorems.hex_69.hex_6f.Thm_Reformulated_TransposeInverseTheory_transposeInv_symm
import Theorems.hex_3a.hex_fb.Thm_Reformulated_TransposeInverseTheory_transposeInv_transposeInv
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
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.CMVal.coe_latticeSub
attribute [local simp] GlobalTheory.CuspRep.lie_apply
attribute [local simp] GlobalTheory.LGrp.checkFun_apply
attribute [local simp] GlobalTheory.LGrp.checkFun_checkFun
attribute [local simp] GlobalTheory.LGrp.lFactor_singleton
attribute [local simp] GlobalTheory.LGrp.lFactor_zero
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
attribute [local simp] Reformulated.TransposeInverseTheory.coe_transposeInv
attribute [local simp] Reformulated.TransposeInverseTheory.transposeInv_symm
attribute [local simp] Reformulated.TransposeInverseTheory.transposeInv_transposeInv



set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Set Topology
open scoped ENNReal
open PositivityTheory.Rg.Tf.Loc
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.QuotStageInt
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
  [SecondCountableTopology G]
variable [MeasurableSpace G] [BorelSpace G]
namespace GlobalTheory.CompanionTheory.QuotStageInt
theorem _root_.solution (T : Subgroup G) (hT : IsClosed (T : Set G)) (μT : Measure T)
    [μT.IsHaarMeasure] [μT.IsInvInvariant] : ∃ ρ, IsQuotNormaliser T μT ρ := by
  classical
  haveI : LocallyCompactSpace T := hT.isClosedEmbedding_subtypeVal.locallyCompactSpace
  haveI : μT.IsMulRightInvariant := by
    rw [← Measure.inv_eq_self μT]; infer_instance
  haveI : SecondCountableTopology T := IsEmbedding.subtypeVal.secondCountableTopology
  haveI : SigmaCompactSpace T := sigmaCompactSpace_of_locallyCompact_secondCountable
  haveI : SigmaFinite μT := Measure.IsHaarMeasure.sigmaFinite μT
  obtain ⟨U, K, hU, hK, hUK, hcov⟩ := exists_open_cover (G := G)
  have hUm : ∀ i, MeasurableSet (U i) := fun i => (hU i).measurableSet
  have hmulT : Measurable fun p : G × T => (p.2 : G) * p.1 :=
    (measurable_subtype_coe.comp measurable_snd).mul measurable_fst
  let f : ℕ → G → ℝ≥0∞ := fun i => (U i).indicator 1
  have hf : ∀ i, Measurable (f i) := fun i => measurable_one.indicator (hUm i)
  let m : ℕ → G → ℝ≥0∞ := fun i g => ∫⁻ t : T, f i ((t : G) * g) ∂μT
  have hmm : ∀ i, Measurable (m i) := fun i => ((hf i).comp hmulT).lintegral_prod_right'
  have hinv : ∀ i (s : T) g, m i ((s : G) * g) = m i g := by
    intro i s g
    have := lintegral_mul_right_eq_self (μ := μT) (fun t : T => f i ((t : G) * g)) s
    simpa [m, mul_assoc] using this
  have hset : ∀ i g, m i g = μT ((fun t : T => (t : G) * g) ⁻¹' U i) := by
    intro i g
    have hme : MeasurableSet ((fun t : T => (t : G) * g) ⁻¹' U i) :=
      (measurable_subtype_coe.mul_const g) (hUm i)
    rw [← lintegral_indicator_one hme]
    rfl
  have hfin : ∀ i g, m i g ≠ ∞ := by
    intro i g
    have hemb : IsClosedEmbedding (fun t : T => (t : G) * g) :=
      (Homeomorph.mulRight g).isClosedEmbedding.comp hT.isClosedEmbedding_subtypeVal
    have hc := hemb.isCompact_preimage (hK i)
    rw [hset]
    exact ne_top_of_le_ne_top hc.measure_lt_top.ne (measure_mono (preimage_mono (hUK i)))
  have hpos : ∀ i g, g ∈ U i → m i g ≠ 0 := by
    intro i g hg
    rw [hset]
    have ho : IsOpen ((fun t : T => (t : G) * g) ⁻¹' U i) :=
      (hU i).preimage (continuous_subtype_val.mul continuous_const)
    exact (ho.measure_pos μT ⟨1, by simpa using hg⟩).ne'
  let A : ℕ → Set G := fun i => {g | m i g ≠ 0}
  have hAm : ∀ i, MeasurableSet (A i) := fun i => (hmm i (measurableSet_singleton 0)).compl
  let B : ℕ → Set G := fun i => A i ∩ ⋂ j : Fin i, (A j)ᶜ
  have hBm : ∀ i, MeasurableSet (B i) := fun i =>
    (hAm i).inter (MeasurableSet.iInter fun j => (hAm j).compl)
  have hBinv : ∀ i (s : T) g, (s : G) * g ∈ B i ↔ g ∈ B i := by
    intro i s g
    simp only [B, A, mem_inter_iff, mem_iInter, mem_compl_iff, mem_setOf_eq, hinv]
  let c : ℕ → G → ℝ≥0∞ := fun i => (B i).indicator (fun g => (m i g)⁻¹)
  have hc : ∀ i, Measurable (c i) := fun i => (hmm i).inv.indicator (hBm i)
  have hcinv : ∀ i (s : T) g, c i ((s : G) * g) = c i g := by
    intro i s g
    by_cases h : g ∈ B i
    · simp only [c, indicator_of_mem h, indicator_of_mem ((hBinv i s g).2 h), hinv]
    · simp only [c, indicator_of_notMem h, indicator_of_notMem (fun h' => h ((hBinv i s g).1 h'))]
  refine ⟨fun g => ∑' i, c i g * f i g, Measurable.ennreal_tsum fun i => (hc i).mul (hf i),
    fun g => ?_⟩
  have e1 : ∫⁻ t : T, ∑' i, c i ((t : G) * g) * f i ((t : G) * g) ∂μT = ∑' i, c i g * m i g := by
    have hmt : ∀ i, AEMeasurable (fun t : T => c i ((t : G) * g) * f i ((t : G) * g)) μT := fun i =>
      (((hc i).mul (hf i)).comp (measurable_subtype_coe.mul_const g)).aemeasurable
    rw [lintegral_tsum hmt]
    refine tsum_congr fun i => ?_
    simp only [hcinv]
    have hfm : Measurable fun t : T => f i ((t : G) * g) :=
      (hf i).comp (measurable_subtype_coe.mul_const g)
    rw [lintegral_const_mul _ hfm]
  rw [e1]
  have hex : ∃ i, g ∈ A i := by
    obtain ⟨i, hi⟩ := hcov g
    exact ⟨i, hpos i g hi⟩
  have hB0 : g ∈ B (Nat.find hex) := by
    refine ⟨Nat.find_spec hex, mem_iInter.2 fun j => ?_⟩
    exact Nat.find_min hex j.2
  have hne : ∀ i, i ≠ Nat.find hex → g ∉ B i := by
    intro i hi hB
    rcases lt_or_gt_of_ne hi with h | h
    · exact Nat.find_min hex h hB.1
    · exact (mem_iInter.1 hB.2 ⟨_, h⟩) (Nat.find_spec hex)
  rw [tsum_eq_single (Nat.find hex) fun i hi => by simp [c, indicator_of_notMem (hne i hi)]]
  simp only [c, indicator_of_mem hB0]
  exact ENNReal.inv_mul_cancel (Nat.find_spec hex) (hfin _ g)
end GlobalTheory.CompanionTheory.QuotStageInt
