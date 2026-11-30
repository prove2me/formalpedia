-- Prove2me | solution 1 for GlobalTheory.GaugeEx.PureUniq.ext_of_pure
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T01:37:59.635381+00:00
-- url     : https://prove2.me/submissions/d5fae779-df2c-4008-95d4-05fa26f92746

import Mathlib
import Definitions.hex_cb.hex_be.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_T2SpaceNumberFieldInfiniteAdeles
import Definitions.hex_8d.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MeasurableEmbeddingAdelicTupleLocalComponentsStatement
import Definitions.hex_18.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IntegralPointsFinitePlaceTensorPropertiesStatement
import Definitions.hex_61.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AdelicTupleMeasureExtOfPureTensorIntegrals
import Theorems.hex_35.hex_f3.Thm_GlobalTheory_GaugeEx_PureUniq_finiteOnCompacts_of_integrable
import Theorems.hex_3b.hex_7d.Thm_GlobalTheory_GaugeEx_PureUniq_basis_compact_open
import Theorems.hex_3c.hex_f1.Thm_GlobalTheory_GaugeEx_PureUniq_exists_seq_cover
import Theorems.hex_28.hex_ba.Thm_Formalism_FrobeniusOrbits_Final_f1
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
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
import Theorems.hex_a1.hex_e4.Thm_ReciprocityTheory_Gal_LocalEulerCharAt_restrict
import Theorems.hex_5c.hex_0c.Thm_ReciprocityTheory_Gal_LocalEulerChar_restrict
import Theorems.hex_a4.hex_3e.Thm_ReciprocityTheory_Gal_LocalFinitenessAt_restrict
import Theorems.hex_0f.hex_e4.Thm_ReciprocityTheory_Gal_LocalFiniteness_restrict
import Theorems.hex_90.hex_48.Thm_ReciprocityTheory_Gal_LocalTateDualityAt_restrict
import Theorems.hex_e9.hex_4c.Thm_ReciprocityTheory_Gal_LocalTateDuality_restrict
import Theorems.hex_5d.hex_e8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonalityAt_restrict
import Theorems.hex_16.hex_c8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonality_restrict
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
open GlobalTheory GlobalTheory.GaugeEx GlobalTheory.GaugeEx.PureUniq
namespace GlobalTheory.GaugeEx.PureUniq
theorem _root_.solution {X I Z₀ : Type} {Z : I → Type} [mX : MeasurableSpace X] [Countable I]
    [TopologicalSpace Z₀] [T2Space Z₀] [LocallyCompactSpace Z₀] [SecondCountableTopology Z₀]
    [MeasurableSpace Z₀] [BorelSpace Z₀]
    [∀ v, TopologicalSpace (Z v)] [∀ v, T2Space (Z v)] [∀ v, LocallyCompactSpace (Z v)]
    [∀ v, TotallyDisconnectedSpace (Z v)] [∀ v, SecondCountableTopology (Z v)]
    [∀ v, MeasurableSpace (Z v)] [∀ v, BorelSpace (Z v)]
    (p : X → Z₀) (q : ∀ v, X → Z v) (L : ∀ v, Set (Z v)) (hL : ∀ v, IsCompact (L v) ∧ IsOpen (L v))
    (he : MeasurableEmbedding fun x => (p x, fun v => q v x))
    (hr : ∀ x, ∀ᶠ v in Filter.cofinite, q v x ∈ L v) (ν ν' : Measure X)
    (h : ∀ K : ∀ v, Set (Z v), (∀ v, IsCompact (K v) ∧ IsOpen (K v)) →
      (∀ᶠ v in Filter.cofinite, K v = L v) → ∀ g : Z₀ → ℝ, Continuous g → HasCompactSupport g →
      IntegrableOn (fun x => g (p x)) {x | ∀ v, q v x ∈ K v} ν ∧
      IntegrableOn (fun x => g (p x)) {x | ∀ v, q v x ∈ K v} ν' ∧
      ∫ x in {x | ∀ v, q v x ∈ K v}, g (p x) ∂ν = ∫ x in {x | ∀ v, q v x ∈ K v}, g (p x) ∂ν') :
    ν = ν' := by
  classical
  have hp : Measurable p := measurable_fst.comp he.measurable
  have hq : ∀ v, Measurable (q v) := fun v =>
    (measurable_pi_apply v).comp (measurable_snd.comp he.measurable)
  have hS : ∀ K : ∀ v, Set (Z v), (∀ v, IsCompact (K v) ∧ IsOpen (K v)) →
      MeasurableSet {x | ∀ v, q v x ∈ K v} := fun K hK => by
    rw [Set.ofPred_forall]
    exact MeasurableSet.iInter fun v => hq v (hK v).2.measurableSet
  have key : ∀ K : ∀ v, Set (Z v), (∀ v, IsCompact (K v) ∧ IsOpen (K v)) →
      (∀ᶠ v in Filter.cofinite, K v = L v) → ∀ A : Set Z₀, MeasurableSet A →
      ν (p ⁻¹' A ∩ {x | ∀ v, q v x ∈ K v}) = ν' (p ⁻¹' A ∩ {x | ∀ v, q v x ∈ K v}) ∧
      (IsCompact A → ν (p ⁻¹' A ∩ {x | ∀ v, q v x ∈ K v}) < ∞) := by
    intro K hK hKL A hA
    have f1 : IsFiniteMeasureOnCompacts ((ν.restrict {x | ∀ v, q v x ∈ K v}).map p) :=
      finiteOnCompacts_of_integrable _ fun g hg hs =>
        (integrable_map_measure hg.aestronglyMeasurable hp.aemeasurable).2 (h K hK hKL g hg hs).1
    have f2 : IsFiniteMeasureOnCompacts ((ν'.restrict {x | ∀ v, q v x ∈ K v}).map p) :=
      finiteOnCompacts_of_integrable _ fun g hg hs =>
        (integrable_map_measure hg.aestronglyMeasurable hp.aemeasurable).2 (h K hK hKL g hg hs).2.1
    have e : (ν.restrict {x | ∀ v, q v x ∈ K v}).map p =
        (ν'.restrict {x | ∀ v, q v x ∈ K v}).map p := by
      refine Measure.ext_of_integral_eq_on_compactlySupported fun f => ?_
      have hf : Continuous (f : Z₀ → ℝ) := f.continuous
      rw [integral_map hp.aemeasurable hf.aestronglyMeasurable,
        integral_map hp.aemeasurable hf.aestronglyMeasurable]
      exact (h K hK hKL f hf f.hasCompactSupport).2.2
    have e1 : ∀ m : Measure X, ((m.restrict {x | ∀ v, q v x ∈ K v}).map p) A =
        m (p ⁻¹' A ∩ {x | ∀ v, q v x ∈ K v}) := fun m => by
      rw [Measure.map_apply hp hA, Measure.restrict_apply (hp hA)]
    refine ⟨by rw [← e1, ← e1, e], fun hc => ?_⟩
    rw [← e1]
    exact hc.measure_lt_top
  choose W hW0 hW hWc using fun v => exists_seq_cover (L v) (hL v)
  set G : Set (Set X) := {t | (∃ A, MeasurableSet A ∧ t = p ⁻¹' A) ∨
    ∃ v U, (IsCompact U ∧ IsOpen U) ∧ t = q v ⁻¹' U} with hG
  have hGm : ∀ t ∈ G, MeasurableSet t := by
    rintro t (⟨A, hA, rfl⟩ | ⟨v, U, hU, rfl⟩)
    · exact hp hA
    · exact hq v hU.2.measurableSet
  have hgen : mX = MeasurableSpace.generateFrom (generatePiSystem G) := by
    rw [generateFrom_generatePiSystem_eq]
    refine le_antisymm ?_ (MeasurableSpace.generateFrom_le hGm)
    have hm : @Measurable X _ (MeasurableSpace.generateFrom G) _
        fun x => (p x, fun v => q v x) := by
      refine Measurable.prodMk (m := MeasurableSpace.generateFrom G) ?_ ?_
      · exact fun A hA => MeasurableSpace.measurableSet_generateFrom (Or.inl ⟨A, hA, rfl⟩)
      · refine @measurable_pi_lambda _ _ _ (MeasurableSpace.generateFrom G) _ _ fun v => ?_
        have hb := (BorelSpace.measurable_eq (α := Z v)).trans
          (basis_compact_open (Z v)).borel_eq_generateFrom
        have : @Measurable X (Z v) (MeasurableSpace.generateFrom G)
            (MeasurableSpace.generateFrom {U : Set (Z v) | IsCompact U ∧ IsOpen U}) (q v) :=
          @measurable_generateFrom _ _ (MeasurableSpace.generateFrom G) _ _ fun U hU =>
            MeasurableSpace.measurableSet_generateFrom (Or.inr ⟨v, U, hU, rfl⟩)
        rw [← hb] at this
        exact this
    have := hm.comap_le
    rwa [he.comap_eq] at this
  have hpi : ∀ t, generatePiSystem G t → ∀ K : ∀ v, Set (Z v),
      (∀ v, IsCompact (K v) ∧ IsOpen (K v)) → (∀ᶠ v in Filter.cofinite, K v = L v) →
      ∀ A : Set Z₀, MeasurableSet A → ∃ K' : ∀ v, Set (Z v),
      (∀ v, IsCompact (K' v) ∧ IsOpen (K' v)) ∧ (∀ᶠ v in Filter.cofinite, K' v = L v) ∧
      ∃ A' : Set Z₀, MeasurableSet A' ∧ t ∩ (p ⁻¹' A ∩ {x | ∀ v, q v x ∈ K v}) =
        p ⁻¹' A' ∩ {x | ∀ v, q v x ∈ K' v} := by
    intro t ht
    induction ht with
    | base hs =>
      intro K hK hKL A hA
      rcases hs with ⟨B, hB, rfl⟩ | ⟨w, U, hU, rfl⟩
      · exact ⟨K, hK, hKL, B ∩ A, hB.inter hA, by rw [Set.preimage_inter, Set.inter_assoc]⟩
      · refine ⟨Function.update K w (U ∩ K w), fun v => ?_, ?_, A, hA, ?_⟩
        · by_cases hv : v = w
          · subst hv
            rw [Function.update_self]
            exact ⟨hU.1.inter (hK v).1, hU.2.inter (hK v).2⟩
          · rw [Function.update_of_ne hv]; exact hK v
        · filter_upwards [hKL, Filter.eventually_cofinite_ne w] with v h1 h2
          rw [Function.update_of_ne h2, h1]
        · ext x
          simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq]
          constructor
          · rintro ⟨h1, h2, h3⟩
            refine ⟨h2, fun v => ?_⟩
            by_cases hv : v = w
            · subst hv
              rw [Function.update_self]
              exact ⟨h1, h3 v⟩
            · rw [Function.update_of_ne hv]; exact h3 v
          · rintro ⟨h2, h3⟩
            have h4 := h3 w
            rw [Function.update_self] at h4
            refine ⟨h4.1, h2, fun v => ?_⟩
            by_cases hv : v = w
            · subst hv; exact h4.2
            · have := h3 v
              rwa [Function.update_of_ne hv] at this
    | inter _ _ _ ih1 ih2 =>
      intro K hK hKL A hA
      obtain ⟨K1, hK1, hKL1, A1, hA1, e1⟩ := ih2 K hK hKL A hA
      obtain ⟨K2, hK2, hKL2, A2, hA2, e2⟩ := ih1 K1 hK1 hKL1 A1 hA1
      exact ⟨K2, hK2, hKL2, A2, hA2, by rw [Set.inter_assoc, e1, e2]⟩
  refine (Measure.ext_iff_of_iUnion_eq_univ (s := fun j : (I →₀ ℕ) × ℕ =>
    p ⁻¹' (compactCovering Z₀ j.2) ∩ {x | ∀ v, q v x ∈ W v (j.1 v)}) ?_).2 ?_
  · refine Set.eq_univ_of_forall fun x => Set.mem_iUnion.2 ?_
    obtain ⟨k, hk⟩ := exists_mem_compactCovering (p x)
    choose c hc using fun v => hWc v (q v x)
    have hfin : (Function.support fun v => if q v x ∈ L v then 0 else c v).Finite := by
      refine (Filter.eventually_cofinite.1 (hr x)).subset fun v hv hv' => hv ?_
      simp [hv']
    refine ⟨(Finsupp.ofSupportFinite _ hfin, k), hk, fun v => ?_⟩
    show q v x ∈ W v (if q v x ∈ L v then 0 else c v)
    split_ifs with hv
    · rw [hW0]; exact hv
    · exact hc v
  · rintro ⟨j, k⟩
    have hC := isCompact_compactCovering Z₀ k
    have hj : ∀ᶠ v in Filter.cofinite, W v (j v) = L v := by
      filter_upwards [j.support.eventually_cofinite_notMem] with v hv
      rw [Finsupp.notMem_support_iff.1 hv, hW0]
    have k0 := key (fun v => W v (j v)) (fun v => hW v _) hj _ hC.measurableSet
    have : IsFiniteMeasure (ν.restrict
        (p ⁻¹' (compactCovering Z₀ k) ∩ {x | ∀ v, q v x ∈ W v (j v)})) :=
      isFiniteMeasure_restrict.2 (k0.2 hC).ne
    refine ext_of_generate_finite _ hgen (isPiSystem_generatePiSystem G) (fun t ht => ?_) ?_
    · have htm : MeasurableSet t := generatePiSystem_measurableSet hGm t ht
      obtain ⟨K', hK', hKL', A', hA', e⟩ :=
        hpi t ht (fun v => W v (j v)) (fun v => hW v _) hj _ hC.measurableSet
      simp only
      rw [Measure.restrict_apply htm, Measure.restrict_apply htm, e]
      exact (key K' hK' hKL' A' hA').1
    · simp only [Measure.restrict_apply_univ]
      exact k0.1
end GlobalTheory.GaugeEx.PureUniq
