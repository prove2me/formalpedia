-- Prove2me | solution 1 for GlobalTheory.GaugeEx.PureUniq.measure_ext_of_pure
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T19:08:42.474139+00:00
-- url     : https://prove2.me/submissions/2e99e6fc-eceb-4eab-b3cc-443a67b25068

import Mathlib
import Definitions.hex_cb.hex_be.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_T2SpaceNumberFieldInfiniteAdeles
import Definitions.hex_8d.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MeasurableEmbeddingAdelicTupleLocalComponentsStatement
import Definitions.hex_18.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IntegralPointsFinitePlaceTensorPropertiesStatement
import Definitions.hex_61.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AdelicTupleMeasureExtOfPureTensorIntegrals
import Theorems.hex_11.hex_d1.Thm_GlobalTheory_GaugeEx_PureUniq_ext_of_pure
import Theorems.hex_4b.hex_8c.Thm_GlobalTheory_GaugeEx_PureUniq_isSB_indicator
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_11.hex_35.Thm_Formalism_MainNotions_Closed_and
import Theorems.hex_eb.hex_d9.Thm_Formalism_MainNotions_FamP_Large_mono
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_97.hex_0d.Thm_GlobalTheory_AdelicUnitaryTop_countable_heightOneSpectrum
import Theorems.hex_7c.hex_39.Thm_GlobalTheory_AdelicUnitaryTop_nonempty_homeomorph
import Theorems.hex_cc.hex_63.Thm_GlobalTheory_GaugeEx_mem_latV_iff
import Theorems.hex_94.hex_d2.Thm_GlobalTheory_T_integralPointsFinitePlaceTensor_properties
import Theorems.hex_fe.hex_a6.Thm_GlobalTheory_T_measurableEmbedding_adelicTuple_localComponents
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
open GlobalTheory GlobalTheory.GaugeEx GlobalTheory.GaugeEx.PureUniq
namespace GlobalTheory.GaugeEx.PureUniq
theorem _root_.solution (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E]
    [Algebra F E] (d' : ℕ) (b' : Module.Basis (Fin d') F E) (n M : ℕ)
    (ν ν' : Measure (Fin n → Fin M → AF F ⊗[F] E))
    (h : ∀ (Φ : (Fin n → Fin M → AF F ⊗[F] E) → ℂ) (Φinf : (Fin n → Fin M → Ainf F ⊗[F] E) → ℂ)
      (Φf : (Fin n → Fin M → Af F ⊗[F] E) → ℂ)
      (Φv : ∀ v : HeightOneSpectrum (𝓞 F), (Fin n → Fin M → Fv F v ⊗[F] E) → ℂ),
      Continuous Φinf → HasCompactSupport Φinf → IsPureFin b' Φf Φv → IsProdInfFin Φ Φinf Φf →
      Integrable Φ ν ∧ Integrable Φ ν' ∧ ∫ X, Φ X ∂ν = ∫ X, Φ X ∂ν') : ν = ν' := by
  classical
  have : FiniteDimensional F E := Module.Finite.of_basis b'
  have : Countable (HeightOneSpectrum (𝓞 F)) := GlobalTheory.AdelicUnitaryTop.countable_heightOneSpectrum F
  have : ∀ v : HeightOneSpectrum (𝓞 F), TotallyDisconnectedSpace (Fv F v ⊗[F] E) := fun v => by
    obtain ⟨e⟩ := GlobalTheory.AdelicUnitaryTop.nonempty_homeomorph (F := F) (E := E) (Fv F v)
    exact e.symm.totallyDisconnectedSpace
  obtain ⟨he, hrange, -, -⟩ := GlobalTheory.T.measurableEmbedding_adelicTuple_localComponents F E d' b' n M
  have hint := (GlobalTheory.T.integralPointsFinitePlaceTensor_properties F E (AlgHom.id F E) d' b').1
  have hL : ∀ v : HeightOneSpectrum (𝓞 F), IsCompact (latV (n := n) (M := M) b' v) ∧
      IsOpen (latV (n := n) (M := M) b' v) := fun v => by
    have e : latV (n := n) (M := M) b' v =
        Set.pi Set.univ fun _ => Set.pi Set.univ fun _ => intV b' v := by
      ext Y
      simp [mem_latV_iff]
    rw [e]
    exact ⟨isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => (hint v).1,
      isOpen_set_pi Set.finite_univ fun _ _ => isOpen_set_pi Set.finite_univ fun _ _ => (hint v).2⟩
  have hr : ∀ X : Fin n → Fin M → AF F ⊗[F] E, ∀ᶠ v : HeightOneSpectrum (𝓞 F) in Filter.cofinite,
      projV v (projFin X) ∈ latV b' v := fun X => by
    have := Set.mem_range_self (f := fun X : (Fin n → Fin M → AF F ⊗[F] E) =>
      (projInf X, fun v : HeightOneSpectrum (𝓞 F) => projV v (projFin X))) X
    rw [hrange] at this
    exact this
  refine ext_of_pure projInf (fun v X => projV v (projFin X)) (fun v => latV b' v) hL he hr ν ν' ?_
  intro K hK hKL g hg hs
  have hS : MeasurableSet {X : Fin n → Fin M → AF F ⊗[F] E | ∀ v, projV v (projFin X) ∈ K v} := by
    rw [Set.ofPred_forall]
    exact MeasurableSet.iInter fun v =>
      ((measurable_pi_apply v).comp (measurable_snd.comp he.measurable)) (hK v).2.measurableSet
  have hprod : IsProdInfFin
      (Set.indicator {X : Fin n → Fin M → AF F ⊗[F] E | ∀ v, projV v (projFin X) ∈ K v}
        fun X => ((g (projInf X) : ℝ) : ℂ))
      (fun Y => ((g Y : ℝ) : ℂ)) (fun X => ∏ᶠ v, (K v).indicator (1 : (Fin n → Fin M → Fv F v ⊗[F] E) → ℂ) (projV v X)) := by
    intro X
    by_cases hX : ∀ v, projV v (projFin X) ∈ K v
    · rw [Set.indicator_of_mem (by exact hX)]
      simp [hX]
    · rw [Set.indicator_of_notMem (by exact hX)]
      obtain ⟨w, hw⟩ := not_forall.1 hX
      have hfin : (Function.mulSupport fun v =>
          (K v).indicator (1 : (Fin n → Fin M → Fv F v ⊗[F] E) → ℂ) (projV v (projFin X))).Finite := by
        refine (Filter.eventually_cofinite.1 ((hr X).and hKL)).subset fun v hv hv' => hv ?_
        have : projV v (projFin X) ∈ K v := hv'.2 ▸ hv'.1
        simp [this]
      show 0 = _ * ∏ᶠ v, (K v).indicator (1 : (Fin n → Fin M → Fv F v ⊗[F] E) → ℂ) (projV v (projFin X))
      rw [finprod_eq_zero _ w (Set.indicator_of_notMem hw _) hfin, mul_zero]
  obtain ⟨h1, h2, h3⟩ := h _ _ _ (fun v => (K v).indicator 1) (Complex.continuous_ofReal.comp hg)
    (hs.comp_left (g := fun r : ℝ => (r : ℂ)) Complex.ofReal_zero)
    ⟨fun v => isSB_indicator (hK v), hKL.mono fun v hv => by simp only [hv], fun _ => rfl⟩ hprod
  rw [integrable_indicator_iff hS] at h1 h2
  rw [integral_indicator hS, integral_indicator hS, integral_complex_ofReal,
    integral_complex_ofReal] at h3
  exact ⟨h1.re, h2.re, by exact_mod_cast h3⟩
end GlobalTheory.GaugeEx.PureUniq
