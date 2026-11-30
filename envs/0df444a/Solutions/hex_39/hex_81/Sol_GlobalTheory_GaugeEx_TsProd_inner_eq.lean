-- Prove2me | solution 1 for GlobalTheory.GaugeEx.TsProd.inner_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T19:11:23.033138+00:00
-- url     : https://prove2.me/submissions/61f3f2d4-cd55-43b6-8d9f-aefd36bc21d8

import Mathlib
import Definitions.hex_cb.hex_be.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_T2SpaceNumberFieldInfiniteAdeles
import Definitions.hex_af.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnitaryStabilizerAnisotropicVectorEquivComplemenStatement
import Definitions.hex_8d.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MeasurableEmbeddingAdelicTupleLocalComponentsStatement
import Definitions.hex_18.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IntegralPointsFinitePlaceTensorPropertiesStatement
import Definitions.hex_ad.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsNiceLocalFieldProductRingInfiniteAdelesComplet
import Definitions.hex_a3.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RestrictedProductMeasureBasicPropertiesStatement
import Definitions.hex_ee.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HermitianQuadraticUnitaryLocalComponents
import Definitions.hex_16.hex_96.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MeasurableSetOrbitExistsMeasurableSectionStatement
import Definitions.hex_f2.hex_90.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TwoStepPairMeasureFiniteOnCompactsStatement
import Definitions.hex_2e.hex_73.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_WittTheoremAdelicOneVectorStatement
import Definitions.hex_cd.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IntegralWittTheoremAlmostAllPlacesStatement
import Definitions.hex_d4.hex_55.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ProductFormulaChangeSetsOutsideFiniteSetStatement
import Definitions.hex_98.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RestrictedProductTailSplitFiniteFactorsStatement
import Definitions.hex_36.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TailProdMulOfLatticeMassMulStatement
import Definitions.hex_1a.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LintegralOrthogonalComplementPairIndepGroupElemeStatement
import Definitions.hex_31.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EventuallyIntegralOrthogonalComplementPairStatement
import Definitions.hex_3d.hex_90.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HermitianQuadraticFormOrbitRationalVectorEqStatement
import Definitions.hex_37.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsLocalComponentsAdelicUnitaryElementStatement
import Definitions.hex_5f.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousUnitaryTwoStepVectorAndTranslatePairStatement
import Definitions.hex_58.hex_81.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AdelicTwoStepMeasureIsRestrictedProductLocal
import Theorems.hex_ad.hex_ea.Thm_GlobalTheory_GaugeEx_TsProd_measurableSet_latV
import Theorems.hex_e1.hex_76.Thm_GlobalTheory_GaugeEx_TsProd_isProd_sets
import Theorems.hex_6c.hex_cf.Thm_GlobalTheory_GaugeEx_TsProd_measurableSet_cyl
import Theorems.hex_24.hex_58.Thm_GlobalTheory_GaugeEx_TsProd_measurable_pair
import Theorems.hex_b5.hex_ee.Thm_GlobalTheory_GaugeEx_TsProd_fst_mem
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_92.hex_85.Thm_GlobalTheory_T_eventually_integral_orthogonalComplement_pair
import Theorems.hex_b1.hex_0c.Thm_GlobalTheory_T_exists_local_components_adelic_unitary_element
import Theorems.hex_b9.hex_b3.Thm_GlobalTheory_T_lintegral_orthogonalComplement_pair_indep_groupElement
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
open GlobalTheory GlobalTheory.GaugeEx GlobalTheory.GaugeEx.TsProd
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {σ : E →ₐ[F] E} {M : ℕ} {J : Matrix (Fin (M + 1)) (Fin (M + 1)) E} {x : Fin 1 → Fin (M + 1) → E}
  {a : F} {B : Matrix (Fin (M + 1)) (Fin M) E} {J' : Matrix (Fin M) (Fin M) E}
  {d : ℕ} (b : Module.Basis (Fin d) F E)
namespace GlobalTheory.GaugeEx.TsProd
theorem _root_.solution (hCM : IsCMExt F E σ) (hS : StepData σ J x a B J')
    {ν' : Measure (Fin 1 → Fin M → AF F ⊗[F] E)}
    {mi' : Measure (Fin 1 → Fin M → Ainf F ⊗[F] E)}
    {mv' : ∀ v : HeightOneSpectrum (𝓞 F), Measure (Fin 1 → Fin M → Fv F v ⊗[F] E)}
    (h : IsProd b ν' mi' mv') (hi : IsInvTup (Ainf F) σ J' mi') (hv : ∀ v, IsInvTup (Fv F v) σ J' (mv' v))
    (S : Finset (HeightOneSpectrum (𝓞 F)))
    (hg : ∀ v ∉ S, ∀ (y : Fin 1 → Fin (M + 1) → Fv F v ⊗[F] E) (g : HA (Fv F v) σ J),
        g • ratTup (F := F) (Fv F v) x = y → y ∈ latV b v →
        mv' v {y' | pairOf (Fv F v) σ J B y g y' ∈ latV b v} = mv' v (latV b v))
    (fi : (Fin 2 → Fin (M + 1) → Ainf F ⊗[F] E) → ℝ≥0∞)
    (fv : ∀ v : HeightOneSpectrum (𝓞 F), (Fin 2 → Fin (M + 1) → Fv F v ⊗[F] E) → ℝ≥0∞)
    (hfi : Measurable fi) (hfv : ∀ v, Measurable (fv v))
    {si : _} (hsi : IsSec (Ainf F) σ J x si)
    {sv : ∀ v : HeightOneSpectrum (𝓞 F), (Fin 1 → Fin (M + 1) → Fv F v ⊗[F] E) → HA (Fv F v) σ J}
    (hsv : ∀ v, IsSec (Fv F v) σ J x (sv v))
    (y : Fin 1 → Fin (M + 1) → AF F ⊗[F] E) (g : HA (AF F) σ J)
    (hy : g • ratTup (F := F) (AF F) x = y) :
    ∫⁻ y', {X : Fin 2 → Fin (M + 1) → AF F ⊗[F] E | ∀ v ∉ S, projV v (projFin X) ∈ latV b v}.indicator
        (fun X => fi (projInf X) * ∏ v ∈ S, fv v (projV v (projFin X))) (pairOf (AF F) σ J B y g y') ∂ν' =
      {X : Fin 1 → Fin (M + 1) → AF F ⊗[F] E | ∀ v ∉ S, projV v (projFin X) ∈ latV b v}.indicator
        (fun X => (∫⁻ y', fi (pairOf (Ainf F) σ J B (projInf X) (si (projInf X)) y') ∂mi') *
          ∏ v ∈ S, ∫⁻ y', fv v (pairOf (Fv F v) σ J B (projV v (projFin X)) (sv v (projV v (projFin X))) y')
            ∂(mv' v)) y * tailProd b mv' S := by
  obtain ⟨gi, gv, h1, h2, h3, h4, h5⟩ := GlobalTheory.T.exists_local_components_adelic_unitary_element F E σ d b M J x B g
  rw [hy] at h1 h2
  by_cases hyL : y ∈ {X : Fin 1 → Fin (M + 1) → AF F ⊗[F] E | ∀ v ∉ S, projV v (projFin X) ∈ latV b v}
  · rw [Set.indicator_of_mem hyL]
    have hA : ∀ v, MeasurableSet {y' | pairOf (Fv F v) σ J B (projV v (projFin y)) (gv v) y' ∈ latV b v} :=
      fun v => measurable_pair (Fv F v) _ _ (measurableSet_latV b σ v 2 (M + 1))
    have key := isProd_sets b h S
      (fun v => {y' | pairOf (Fv F v) σ J B (projV v (projFin y)) (gv v) y' ∈ latV b v}) hA
      (by
        filter_upwards [GlobalTheory.T.eventually_integral_orthogonalComplement_pair F E σ d b M J x a B J' hS, h5, S.finite_toSet.compl_mem_cofinite]
          with v e1 e2 e3
        ext y'
        simp [e1 _ e2, hyL v e3])
      (fun v hv => hg v hv _ _ (h2 v).symm (hyL v hv))
      (fun y' => fi (pairOf (Ainf F) σ J B (projInf y) gi y'))
      (fun v y' => fv v (pairOf (Fv F v) σ J B (projV v (projFin y)) (gv v) y'))
      (hfi.comp (measurable_pair (Ainf F) _ _)) (fun v => (hfv v).comp (measurable_pair (Fv F v) _ _))
    rw [← GlobalTheory.T.lintegral_orthogonalComplement_pair_indep_groupElement F E σ hCM (Ainf F) M J x a B J' mi' hS hi (projInf y) gi _
      (h1.symm.trans (hsi _ ⟨gi, h1.symm⟩).symm) fi hfi,
      Finset.prod_congr rfl fun v _ => (GlobalTheory.T.lintegral_orthogonalComplement_pair_indep_groupElement F E σ hCM (Fv F v) M J x a B J' (mv' v) hS (hv v)
        (projV v (projFin y)) (gv v) _ ((h2 v).symm.trans (hsv v _ ⟨gv v, (h2 v).symm⟩).symm)
        (fv v) (hfv v)).symm, ← key, ← lintegral_indicator (measurableSet_cyl b S _ hA)]
    refine lintegral_congr fun y' => ?_
    by_cases hq : ∀ v ∉ S, pairOf (Fv F v) σ J B (projV v (projFin y)) (gv v) (projV v (projFin y')) ∈ latV b v
    · rw [Set.indicator_of_mem (by simpa only [Set.mem_setOf_eq, h4] using hq),
        Set.indicator_of_mem (by simpa only [Set.mem_setOf_eq] using hq)]
      simp only [h3, h4]
    · rw [Set.indicator_of_notMem (by simpa only [Set.mem_setOf_eq, h4] using hq),
        Set.indicator_of_notMem (by simpa only [Set.mem_setOf_eq] using hq)]
  · rw [Set.indicator_of_notMem hyL, zero_mul]
    refine (lintegral_congr fun y' => ?_).trans lintegral_zero
    refine Set.indicator_of_notMem (fun hm => hyL fun v hv => ?_) _
    have := hm v hv
    rw [h4] at this
    exact fst_mem b this
end GlobalTheory.GaugeEx.TsProd
