-- Prove2me | solution 1 for Formalism.L2.SG.Pf.Carrier.JointQuot.chart_haar
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T01:09:24.67496+00:00
-- url     : https://prove2.me/submissions/0dfe1e91-b37a-40be-b6af-093fad08aff6

import Mathlib
import Definitions.hex_7a.hex_60.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CarrierJointQuotMeas
import Definitions.hex_04.hex_94.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_QuotIndepPf
import Definitions.hex_c4.hex_fc.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CarrierJointQuotGeo
import Theorems.hex_59.hex_4e.Thm_Formalism_L2_SG_Pf_Carrier_JointQuot_chart_closed
import Theorems.hex_d2.hex_c6.Thm_Formalism_L2_SG_Pf_Carrier_JointQuot_map_comm_eq
import Theorems.hex_5f.hex_51.Thm_Formalism_DoubleCosetMeasures_P_Phase_blk_revF
import Theorems.hex_30.hex_99.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_revF
import Theorems.hex_c2.hex_12.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_val
import Theorems.hex_29.hex_6d.Thm_Formalism_FourierDecayAlt_P_A5x5_mv_apply
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_dd.hex_6a.Thm_Formalism_L2_SG_Pf_QuotIndep_QuotIndepPf_exists_bruhat
import Theorems.hex_73.hex_76.Thm_Formalism_L2_S_ptEquiv_apply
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
import Theorems.hex_fb.hex_fe.Thm_Reformulated_AutPerF_AcrisZero_map_map
import Theorems.hex_80.hex_66.Thm_Reformulated_AutPerF_Acris_map_map
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_05.hex_9b.Thm_Reformulated_AutPerF_AinfInv_map_map
import Theorems.hex_8e.hex_96.Thm_Reformulated_AutPerF_Ainf_map_map
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_0e.hex_c4.Thm_Reformulated_AutPerF_BcrisPlus_map_map
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_79.hex_f6.Thm_Reformulated_AutPerF_Bcris_map_map
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_fb.hex_8f.Thm_Reformulated_AutPerF_BdR_map_map
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_93.hex_55.Thm_Reformulated_AutPerF_Bst_map_map
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_3c.hex_9b.Thm_Reformulated_AutPerF_PFlat_map_map
import Theorems.hex_82.hex_bd.Thm_Reformulated_AutPerF_Tilt_map_map
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_d8.hex_d6.Thm_Reformulated_AutPerF_tateModule_map_map
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.DoubleCosetMeasures.P.Phase.blk_revF
attribute [local simp] Formalism.DoubleCosetMeasures.P.Phase.revF_revF
attribute [local simp] Formalism.DoubleCosetMeasures.P.Phase.revF_val
attribute [local simp] Formalism.FourierDecayAlt.P.A5x5.mv_apply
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
attribute [local simp] Formalism.L2.S.ptEquiv_apply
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
noncomputable section
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S
open scoped ENNReal
open Matrix
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.Carrier Formalism.L2.SG.Pf.Carrier.JointQuot
open Formalism.L2.SG.RealObj
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [LocallyCompactSpace H]
  [T2Space H] [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]
  {C : Type*} [TopologicalSpace C] [MeasurableSpace C] [BorelSpace C]
namespace Formalism.L2.SG.Pf.Carrier.JointQuot
theorem _root_.solution (S : Set H) (κ : H → C) (φ : C → H) (μC : Measure C) (hκ : Continuous κ) (hφ : Continuous φ)
    (hφS : ∀ c, φ c ∈ S) (hφκ : ∀ y ∈ S, φ (κ y) = y) (hκφ : ∀ c, κ (φ c) = c)
    (h1 : (1 : H) ∈ S) (hmul : ∀ s ∈ S, ∀ t ∈ S, s * t ∈ S) (hinv : ∀ s ∈ S, s⁻¹ ∈ S)
    (hL : ∀ s ∈ S, MeasurePreserving (fun c => κ (s * φ c)) μC μC)
    (hI : MeasurePreserving (fun c => κ (φ c)⁻¹) μC μC)
    [SigmaFinite μC] [IsFiniteMeasureOnCompacts μC] [Measure.IsOpenPosMeasure μC] [Nonempty C] :
    SigmaFinite (μC.map φ) ∧ μC.map φ ≠ 0 ∧ μC.map φ Sᶜ = 0 ∧
      (∀ s ∈ S, (μC.map φ).map (fun x => s * x) = μC.map φ) ∧
      (μC.map φ).map (fun s => s⁻¹) = μC.map φ ∧ (μC.map φ).map κ = μC ∧
      ∃ b : H → ℝ≥0∞, Measurable b ∧ (∀ x, b x ≠ ⊤) ∧ ∀ x, ∫⁻ s, b (s * x) ∂(μC.map φ) = 1 := by
  have hSc : IsClosed S := chart_closed S κ φ hκ hφ hφS hφκ
  have hrange : Set.range φ = S := by
    ext y; constructor
    · rintro ⟨c, rfl⟩; exact hφS c
    · intro hy; exact ⟨κ y, hφκ y hy⟩
  have hemb : MeasurableEmbedding φ :=
    MeasurableEmbedding.of_measurable_inverse hφ.measurable (hrange ▸ hSc.measurableSet)
      hκ.measurable hκφ
  have hσ : SigmaFinite (μC.map φ) := hemb.sigmaFinite_map
  have hμC0 : μC ≠ 0 := by
    intro h
    have h2 := (isOpen_univ.measure_pos μC Set.univ_nonempty).ne'
    rw [h] at h2; exact h2 rfl
  have hne : μC.map φ ≠ 0 := fun h => hμC0 ((Measure.map_eq_zero_iff hφ.measurable.aemeasurable).mp h)
  have hcompl : μC.map φ Sᶜ = 0 := by
    rw [Measure.map_apply hφ.measurable hSc.isOpen_compl.measurableSet]
    have h2 : φ ⁻¹' Sᶜ = ∅ := by ext c; simp [hφS c]
    rw [h2, measure_empty]
  have hleft : ∀ s ∈ S, (μC.map φ).map (fun x => s * x) = μC.map φ := fun s hs =>
    map_comm_eq μC φ hφ.measurable _ (hL s hs) _ (measurable_const_mul s)
      (fun c => (hφκ _ (hmul s hs _ (hφS c))).symm)
  have hinvν : (μC.map φ).map (fun s => s⁻¹) = μC.map φ :=
    map_comm_eq μC φ hφ.measurable _ hI _ measurable_inv (fun c => (hφκ _ (hinv _ (hφS c))).symm)
  have hκmap : (μC.map φ).map κ = μC := by
    rw [Measure.map_map hκ.measurable hφ.measurable]
    have h2 : κ ∘ φ = id := funext hκφ
    rw [h2, Measure.map_id]
  refine ⟨hσ, hne, hcompl, hleft, hinvν, hκmap, ?_⟩
  have hright : ∀ t ∈ S, (μC.map φ).map (fun x => x * t) = μC.map φ := by
    intro t ht
    have hc : (fun x : H => x * t) = (fun x : H => x⁻¹) ∘ (fun x => t⁻¹ * x) ∘ (fun x : H => x⁻¹) := by
      funext x; simp [_root_.mul_inv_rev]
    rw [hc, ← Measure.map_map measurable_inv ((measurable_const_mul _).comp measurable_inv),
      ← Measure.map_map (measurable_const_mul _) measurable_inv, hinvν, hleft _ (hinv t ht), hinvν]
  let S' : Subgroup H :=
    { carrier := S, mul_mem' := fun {a b} ha hb => hmul a ha b hb, one_mem' := h1,
      inv_mem' := fun {a} ha => hinv a ha }
  have hS'c : IsClosed (S' : Set H) := hSc
  let e : C ≃ₜ S' :=
    { toFun := fun c => ⟨φ c, hφS c⟩, invFun := fun y => κ y, left_inv := fun c => hκφ c,
      right_inv := fun y => Subtype.ext (hφκ y y.2), continuous_toFun := hφ.subtype_mk _,
      continuous_invFun := hκ.comp continuous_subtype_val }
  let μS : Measure S' := μC.map e.toMeasurableEquiv
  have hval : (μS.map Subtype.val : Measure H) = μC.map φ := by
    rw [Measure.map_map measurable_subtype_coe e.toMeasurableEquiv.measurable]
    rfl
  have hvemb : MeasurableEmbedding (Subtype.val : S' → H) :=
    MeasurableEmbedding.subtype_coe hS'c.measurableSet
  haveI : μS.IsMulRightInvariant := ⟨fun g => by
    have h2 : (μS.map (fun x => x * g)).map Subtype.val = μS.map Subtype.val := by
      rw [Measure.map_map measurable_subtype_coe (measurable_mul_const g)]
      have h3 : (Subtype.val ∘ fun x : S' => x * g) = (fun y : H => y * (g : H)) ∘ Subtype.val := by
        funext x; simp
      rw [h3, ← Measure.map_map (measurable_mul_const _) measurable_subtype_coe, hval, hright _ g.2]
    rw [← hvemb.comap_map (μS.map (fun x => x * g)), h2, hvemb.comap_map]⟩
  haveI : IsFiniteMeasureOnCompacts μS := ⟨fun K hK => by
    show μC.map e.toMeasurableEquiv K < ⊤
    rw [MeasurableEquiv.map_apply, Homeomorph.toMeasurableEquiv_coe, ← Homeomorph.image_symm]
    exact (hK.image e.symm.continuous).measure_lt_top⟩
  haveI : Measure.IsOpenPosMeasure μS := ⟨fun U hU hne' => by
    show μC.map e.toMeasurableEquiv U ≠ 0
    rw [MeasurableEquiv.map_apply, Homeomorph.toMeasurableEquiv_coe]
    exact (hU.preimage e.continuous).measure_ne_zero μC (hne'.preimage e.surjective)⟩
  obtain ⟨b, hb, hb1⟩ := Formalism.L2.SG.Pf.QuotIndep.QuotIndepPf.exists_bruhat S' hS'c μS
  have hb1' : ∀ x, ∫⁻ s, b (s * x) ∂(μC.map φ) = 1 := by
    intro x
    rw [← hval, lintegral_map (show Measurable (fun s : H => b (s * x)) from hb.comp (measurable_mul_const x)) measurable_subtype_coe]
    exact hb1 x
  refine ⟨fun x => if b x = ⊤ then 0 else b x, ?_, ?_, fun x => ?_⟩
  · exact Measurable.ite (hb (measurableSet_singleton ⊤)) measurable_const hb
  · intro x
    show (if b x = ⊤ then 0 else b x) ≠ ⊤
    split_ifs with h
    · exact ENNReal.zero_ne_top
    · exact h
  · rw [← hb1' x]
    apply lintegral_congr_ae
    have h4 := ae_lt_top (μ := μC.map φ) (show Measurable (fun s : H => b (s * x)) from hb.comp (measurable_mul_const x))
      (by rw [hb1' x]; exact ENNReal.one_ne_top)
    filter_upwards [h4] with s hs
    have hs' : b (s * x) ≠ ⊤ := hs.ne
    simp [hs']
end Formalism.L2.SG.Pf.Carrier.JointQuot
