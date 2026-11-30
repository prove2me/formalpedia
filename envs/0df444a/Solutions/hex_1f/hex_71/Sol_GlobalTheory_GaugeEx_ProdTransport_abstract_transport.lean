-- Prove2me | solution 1 for GlobalTheory.GaugeEx.ProdTransport.abstract_transport
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T01:37:21.926838+00:00
-- url     : https://prove2.me/submissions/a565b47a-ee97-4ad4-aee2-335617e77c74

import Mathlib
import Definitions.hex_cb.hex_be.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_T2SpaceNumberFieldInfiniteAdeles
import Definitions.hex_8d.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MeasurableEmbeddingAdelicTupleLocalComponentsStatement
import Definitions.hex_18.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IntegralPointsFinitePlaceTensorPropertiesStatement
import Definitions.hex_c1.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsRestrictedProductTupleMeasureMapLeftRightActio
import Theorems.hex_63.hex_07.Thm_GlobalTheory_GaugeEx_ProdTransport_tprod_tail_split
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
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
open NumberField IsDedekindDomain MeasureTheory Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.GaugeEx
open scoped TensorProduct NNReal ENNReal
noncomputable section
open GlobalTheory GlobalTheory.GaugeEx GlobalTheory.GaugeEx.ProdTransport
namespace GlobalTheory.GaugeEx.ProdTransport
theorem _root_.solution {ι X Xi : Type*} {Xv : ι → Type*} [MeasurableSpace X] [MeasurableSpace Xi]
    [∀ v, MeasurableSpace (Xv v)] (pI : X → Xi) (pv : ∀ v, X → Xv v) (hpv : ∀ v, Measurable (pv v))
    (L : ∀ v, Set (Xv v)) (hL : ∀ v, MeasurableSet (L v))
    (T : X ≃ᵐ X) (Ti : Xi → Xi) (Tv : ∀ v, Xv v → Xv v) (hTi : Measurable Ti)
    (hTv : ∀ v, Measurable (Tv v)) (hci : ∀ x, pI (T x) = Ti (pI x))
    (hcv : ∀ v x, pv v (T x) = Tv v (pv v x)) (S₀ : Finset ι) (hS₀ : ∀ v ∉ S₀, Tv v ⁻¹' L v = L v)
    (ν : Measure X) (mi : Measure Xi) (mv : ∀ v, Measure (Xv v))
    (hfin : ∀ v, mv v (Tv v ⁻¹' L v) ≠ ∞)
    (hsum : Summable fun v => |((mv v).map (Tv v) (L v)).toReal - 1|)
    (H : ∀ (S : Finset ι) (fi : Xi → ℝ≥0∞) (fv : ∀ v, Xv v → ℝ≥0∞),
      Measurable fi → (∀ v, Measurable (fv v)) →
      ∫⁻ x in {x | ∀ v ∉ S, pv v x ∈ L v}, fi (pI x) * ∏ v ∈ S, fv v (pv v x) ∂ν =
        (∫⁻ y, fi y ∂mi) * (∏ v ∈ S, ∫⁻ y, fv v y ∂(mv v)) *
          ENNReal.ofReal (∏' v : {v // v ∉ S}, (mv v.1 (L v.1)).toReal))
    (S : Finset ι) (fi : Xi → ℝ≥0∞) (fv : ∀ v, Xv v → ℝ≥0∞)
    (hfi : Measurable fi) (hfv : ∀ v, Measurable (fv v)) :
    ∫⁻ x in {x | ∀ v ∉ S, pv v x ∈ L v}, fi (pI x) * ∏ v ∈ S, fv v (pv v x) ∂(ν.map T) =
      (∫⁻ y, fi y ∂(mi.map Ti)) * (∏ v ∈ S, ∫⁻ y, fv v y ∂((mv v).map (Tv v))) *
        ENNReal.ofReal (∏' v : {v // v ∉ S}, ((mv v.1).map (Tv v.1) (L v.1)).toReal) := by
  classical
  have hsub : S ⊆ S ∪ S₀ := Finset.subset_union_left
  have hTL : ∀ v, MeasurableSet (Tv v ⁻¹' L v) := fun v => hTv v (hL v)
  let gv : ∀ v, Xv v → ℝ≥0∞ := fun v =>
    if v ∈ S then fv v ∘ Tv v else (Tv v ⁻¹' L v).indicator 1
  have hgv : ∀ v, Measurable (gv v) := by
    intro v
    by_cases h : v ∈ S
    · simpa [gv, h] using (hfv v).comp (hTv v)
    · simpa [gv, h] using (measurable_one.indicator (hTL v))
  have key := H (S ∪ S₀) (fi ∘ Ti) gv (hfi.comp hTi) hgv
  let B : Set X := {x | ∀ v ∈ (S ∪ S₀) \ S, pv v x ∈ Tv v ⁻¹' L v}
  have hB : MeasurableSet B := by
    have : B = ⋂ v ∈ (S ∪ S₀) \ S, pv v ⁻¹' (Tv v ⁻¹' L v) := by
      ext x; simp only [B, Set.mem_setOf_eq, Set.mem_iInter, Set.mem_preimage]
    rw [this]
    exact Finset.measurableSet_biInter _ fun v _ => hpv v (hTL v)
  have hset : T ⁻¹' {x | ∀ v ∉ S, pv v x ∈ L v} = B ∩ {x | ∀ v ∉ S ∪ S₀, pv v x ∈ L v} := by
    ext x
    simp only [B, Set.mem_preimage, Set.mem_setOf_eq, Set.mem_inter_iff, hcv]
    constructor
    · intro h
      refine ⟨fun v hv => h v (Finset.mem_sdiff.1 hv).2, fun v hv => ?_⟩
      rw [← hS₀ v fun h' => hv (Finset.mem_union_right _ h')]
      exact h v fun h' => hv (hsub h')
    · rintro ⟨h1, h2⟩ v hv
      by_cases h : v ∈ S ∪ S₀
      · exact h1 v (Finset.mem_sdiff.2 ⟨h, hv⟩)
      · have := h2 v h
        rwa [← hS₀ v fun h' => h (Finset.mem_union_right _ h')] at this
  have hl : ∫⁻ x in {x | ∀ v ∉ S, pv v x ∈ L v}, fi (pI x) * ∏ v ∈ S, fv v (pv v x) ∂(ν.map T) =
      ∫⁻ x in {x | ∀ v ∉ S ∪ S₀, pv v x ∈ L v},
        (fi ∘ Ti) (pI x) * ∏ v ∈ S ∪ S₀, gv v (pv v x) ∂ν := by
    rw [T.restrict_map, lintegral_map_equiv, hset, ← Measure.restrict_restrict hB,
      ← lintegral_indicator hB]
    refine lintegral_congr fun x => ?_
    rw [← Finset.prod_sdiff hsub]
    have e1 : ∏ v ∈ S, gv v (pv v x) = ∏ v ∈ S, fv v (pv v (T x)) :=
      Finset.prod_congr rfl fun v hv => by simp [gv, hv, hcv]
    rw [e1]
    by_cases hx : x ∈ B
    · have e2 : ∏ v ∈ (S ∪ S₀) \ S, gv v (pv v x) = 1 :=
        Finset.prod_eq_one fun v hv => by
          simp only [gv, if_neg (Finset.mem_sdiff.1 hv).2]
          exact Set.indicator_of_mem (hx v hv) _
      rw [Set.indicator_of_mem hx, e2, one_mul, hci]; rfl
    · rw [Set.indicator_of_notMem hx]
      simp only [B, Set.mem_setOf_eq, not_forall] at hx
      obtain ⟨v, hv, hv'⟩ := hx
      have e2 : ∏ v ∈ (S ∪ S₀) \ S, gv v (pv v x) = 0 :=
        Finset.prod_eq_zero hv (by
          simp only [gv, if_neg (Finset.mem_sdiff.1 hv).2]
          exact Set.indicator_of_notMem hv' _)
      rw [e2, zero_mul, mul_zero]
  rw [hl, key, tprod_tail_split _ hsum S (S ∪ S₀) hsub, ← Finset.prod_sdiff hsub,
    ENNReal.ofReal_mul (Finset.prod_nonneg fun _ _ => ENNReal.toReal_nonneg),
    ENNReal.ofReal_prod_of_nonneg (fun _ _ => ENNReal.toReal_nonneg), lintegral_map hfi hTi]
  have e1 : ∏ v ∈ S, ∫⁻ y, gv v y ∂(mv v) = ∏ v ∈ S, ∫⁻ y, fv v y ∂((mv v).map (Tv v)) :=
    Finset.prod_congr rfl fun v hv => by
      rw [lintegral_map (hfv v) (hTv v)]; simp [gv, hv]
  have e2 : ∏ v ∈ (S ∪ S₀) \ S, ∫⁻ y, gv v y ∂(mv v) =
      ∏ v ∈ (S ∪ S₀) \ S, ENNReal.ofReal ((mv v).map (Tv v) (L v)).toReal :=
    Finset.prod_congr rfl fun v hv => by
      simp only [gv, if_neg (Finset.mem_sdiff.1 hv).2]
      rw [lintegral_indicator_one (hTL v), Measure.map_apply (hTv v) (hL v),
        ENNReal.ofReal_toReal (hfin v)]
  have e3 : ∏' v : {v // v ∉ S ∪ S₀}, (mv v.1 (L v.1)).toReal =
      ∏' v : {v // v ∉ S ∪ S₀}, ((mv v.1).map (Tv v.1) (L v.1)).toReal :=
    tprod_congr fun v => by
      rw [Measure.map_apply (hTv v) (hL v), hS₀ v.1 fun h' => v.2 (Finset.mem_union_right _ h')]
  rw [e1, e2, e3]
  simp only [Function.comp]
  ring
end GlobalTheory.GaugeEx.ProdTransport
