-- Prove2me | solution 1 for Formalism.IndefR.Fin.charCompleteB_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T02:28:27.096882+00:00
-- url     : https://prove2.me/submissions/fa0081d5-292b-4771-a759-145cd6348a5b

import Definitions.hex_3f.hex_97.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_IntegrableOnOfPeriodic
import Definitions.hex_f4.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_CharCompl
import Theorems.hex_50.hex_74.Thm_Formalism_IndefR_Fin_compact_QO
import Theorems.hex_6b.hex_e5.Thm_Formalism_IndefR_Fin_integrableOn_mul_comp
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_22.hex_e9.Thm_Formalism_FrobeniusOrbits_Final_real
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_99.hex_db.Thm_Formalism_GradedWeylDivisibility_CoeffHom_pow
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_f6.hex_73.Thm_Formalism_HermitianLatticeCounting_P_GoodMap_comp
import Theorems.hex_99.hex_73.Thm_Formalism_IndefR_Fin_bdd_of_periodic
import Theorems.hex_e0.hex_22.Thm_Formalism_IndefR_Fin_integrableOn_of_periodic
import Theorems.hex_8d.hex_68.Thm_Formalism_IndefR_Fin_measure_FD_lt_top
import Theorems.hex_ea.hex_66.Thm_Formalism_IndefR_Fin_psi_ne
import Theorems.hex_cb.hex_ae.Thm_Formalism_IndefR_Fin_symplO_add_left
import Theorems.hex_0f.hex_57.Thm_Formalism_IndefR_PHeisFC_countable_ratL
import Theorems.hex_24.hex_60.Thm_Formalism_L2_Col_IntAt_add
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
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
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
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
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory
  IsDedekindDomain NumberField Matrix Topology
open scoped TensorProduct ComplexConjugate Pointwise
open Formalism Formalism.IndefR Formalism.IndefR.Fin
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {ψ : AddChar (AF D.host.F) ℂ} (S T : HSp D)
namespace Formalism.IndefR.Fin
theorem _root_.solution (hψ : IsStdChar D ψ (-1))
    (ha : ∀ x : MO S T, (∀ γ, ψ (symplO S T x (ratW T S γ)) = 1) → x ∈ ratL T S)
    (μ : Measure (MO S T)) (𝓕 : Set (MO S T)) (hμ : μ.IsAddHaarMeasure)
    (h𝓕 : IsAddFundamentalDomain (ratL T S) 𝓕 μ) (φ : MO S T → ℂ) (hφc : Continuous φ)
    (hφp : ∀ γ w, φ (ratW T S γ + w) = φ w)
    (hcoef : ∀ γ, ∫ w in 𝓕, φ w * ψ (symplO S T w (ratW T S γ)) ∂μ = 0) : φ = 0 := by
  have := compact_QO S T

  have hvan : ∀ g ∈ Achar S T hψ, ∫ z in 𝓕, φ z * g (z : QO S T) ∂μ = 0 := by
    intro g hg
    induction hg using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨a, rfl⟩ := hx
      exact hcoef a
    | zero => simp
    | add x y hx hy h1 h2 =>
      simp only [ContinuousMap.add_apply, mul_add]
      rw [integral_add (integrableOn_mul_comp S T hψ hφc hφp x μ 𝓕 hμ h𝓕)
        (integrableOn_mul_comp S T hψ hφc hφp y μ 𝓕 hμ h𝓕), h1, h2, add_zero]
    | smul c x hx h =>
      simp only [ContinuousMap.smul_apply, smul_eq_mul]
      have e : (fun z : MO S T => φ z * (c * x (z : QO S T))) = fun z => c * (φ z * x (z : QO S T)) := by
        funext z; ring
      rw [e, integral_const_mul, h, mul_zero]

  have hsep : (Achar S T hψ).SeparatesPoints := by
    intro q q' hqq'
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective q
    obtain ⟨x', rfl⟩ := QuotientAddGroup.mk_surjective q'
    have hnot : x - x' ∉ ratL T S := by
      intro h
      apply hqq'
      rw [QuotientAddGroup.eq]
      have : -x + x' = -(x - x') := by abel
      rw [this]; exact neg_mem h
    obtain ⟨γ, hγ⟩ : ∃ γ, ψ (symplO S T (x - x') (ratW T S γ)) ≠ 1 := by
      by_contra h
      push Not at h
      exact hnot (ha _ h)
    refine ⟨chiC S T hψ γ, ⟨chiC S T hψ γ, Submodule.subset_span ⟨γ, rfl⟩, rfl⟩, ?_⟩
    intro heq
    apply hγ
    have e1 : symplO S T x (ratW T S γ) = symplO S T (x - x') (ratW T S γ) + symplO S T x' (ratW T S γ) := by
      rw [← symplO_add_left, sub_add_cancel]
    have h1 : chiC S T hψ γ (x : QO S T) = chiC S T hψ γ (x' : QO S T) := heq
    rw [chiC_apply, chiC_apply, e1, AddChar.map_add_eq_mul] at h1
    have hne := psi_ne hψ (symplO S T x' (ratW T S γ))
    calc ψ (symplO S T (x - x') (ratW T S γ))
        = ψ (symplO S T (x - x') (ratW T S γ)) * ψ (symplO S T x' (ratW T S γ)) /
            ψ (symplO S T x' (ratW T S γ)) := by field_simp
      _ = 1 := by rw [h1, div_self hne]
  have hclos := ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints (Achar S T hψ) hsep

  have hcp : ∀ a z, conj (φ (ratW T S a + z)) = conj (φ z) := fun a z => by rw [hφp]
  let φb : C(QO S T, ℂ) := liftC S T (fun z => conj (φ z)) hcp (Complex.continuous_conj.comp hφc)
  have hmem : φb ∈ closure ((Achar S T hψ : Set C(QO S T, ℂ))) := by
    have : φb ∈ (Achar S T hψ).topologicalClosure := by rw [hclos]; exact StarSubalgebra.mem_top
    exact this

  obtain ⟨C, hC⟩ := bdd_of_periodic S T φ hφc (fun a z => by rw [hφp])
  have hfin := measure_FD_lt_top S T μ 𝓕 hμ h𝓕
  have hint0 : ∫ z in 𝓕, φ z * conj (φ z) ∂μ = 0 := by
    refine norm_le_zero_iff.1 (le_of_forall_pos_le_add fun ε hε => ?_)
    have hC0 : 0 ≤ C := le_trans (norm_nonneg _) (hC 0)
    set M := μ.real 𝓕
    have hM : 0 ≤ M := measureReal_nonneg
    obtain ⟨b, hb, hdist⟩ := Metric.mem_closure_iff.1 hmem (ε / ((C + 1) * (M + 1)))
      (by positivity)
    have e : ∫ z in 𝓕, φ z * conj (φ z) ∂μ = ∫ z in 𝓕, φ z * (φb - b) (z : QO S T) ∂μ := by
      have h1 := hvan b hb
      have h2 : ∫ z in 𝓕, φ z * (φb - b) (z : QO S T) ∂μ =
          ∫ z in 𝓕, φ z * φb (z : QO S T) ∂μ - ∫ z in 𝓕, φ z * b (z : QO S T) ∂μ := by
        simp only [ContinuousMap.sub_apply, mul_sub]
        exact integral_sub (integrableOn_mul_comp S T hψ hφc hφp φb μ 𝓕 hμ h𝓕)
          (integrableOn_mul_comp S T hψ hφc hφp b μ 𝓕 hμ h𝓕)
      rw [h2, h1, sub_zero]
      rfl
    rw [e, zero_add]
    have hbd : ∀ z ∈ 𝓕, ‖φ z * (φb - b) (z : QO S T)‖ ≤ C * (ε / ((C + 1) * (M + 1))) := by
      intro z _
      rw [norm_mul]
      refine mul_le_mul (hC z) ?_ (norm_nonneg _) hC0
      refine le_trans (ContinuousMap.norm_coe_le_norm _ _) ?_
      rw [← dist_eq_norm]; exact hdist.le
    calc ‖∫ z in 𝓕, φ z * (φb - b) (z : QO S T) ∂μ‖
        ≤ C * (ε / ((C + 1) * (M + 1))) * M := norm_setIntegral_le_of_norm_le_const hfin hbd
      _ ≤ ε := by
          rw [show C * (ε / ((C + 1) * (M + 1))) * M = ε * (C / (C + 1)) * (M / (M + 1)) by
            field_simp]
          have h1 : C / (C + 1) ≤ 1 := (div_le_one (by positivity)).2 (by linarith)
          have h2 : M / (M + 1) ≤ 1 := (div_le_one (by positivity)).2 (by linarith)
          have h3 : 0 ≤ C / (C + 1) := by positivity
          have h4 : 0 ≤ M / (M + 1) := by positivity
          nlinarith [mul_le_mul h1 h2 h4 zero_le_one]

  have hsq : ∫ z in 𝓕, ‖φ z‖ ^ 2 ∂μ = 0 := by
    have e : (fun z => φ z * conj (φ z)) = fun z => ((‖φ z‖ ^ 2 : ℝ) : ℂ) := by
      funext z; rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [e, integral_complex_ofReal] at hint0
    exact_mod_cast hint0
  have hInt : IntegrableOn (fun z => ‖φ z‖ ^ 2) 𝓕 μ :=
    integrableOn_of_periodic S T (fun z => ‖φ z‖ ^ 2) (hφc.norm.pow 2)
      (fun a z => by rw [hφp]) μ 𝓕 hμ h𝓕
  have hae := (integral_eq_zero_iff_of_nonneg (fun z => by positivity) hInt).1 hsq

  set t : Set (MO S T) := {z | φ z ≠ 0} with ht
  have hto : IsOpen t := isOpen_ne_fun hφc continuous_const
  have ht𝓕 : μ (t ∩ 𝓕) = 0 := by
    have h1 : (μ.restrict 𝓕) t = 0 := by
      rw [Filter.EventuallyEq, ae_iff] at hae
      refine measure_mono_null (fun z hz => ?_) hae
      simp only [Set.mem_setOf_eq, Pi.zero_apply]
      intro h0
      exact hz (by simpa using h0)
    rwa [Measure.restrict_apply hto.measurableSet] at h1
  have := Formalism.IndefR.PHeisFC.countable_ratL T S
  have : MeasurableConstVAdd (ratL T S) (MO S T) :=
    ⟨fun c => (continuous_const.add continuous_id).measurable⟩
  have : VAddInvariantMeasure (ratL T S) (MO S T) μ :=
    ⟨fun c s _ => measure_preimage_add μ (c : MO S T) s⟩
  have hinv : ∀ g : ratL T S, g +ᵥ t = t := by
    intro g
    ext z
    rw [Set.mem_vadd_set_iff_neg_vadd_mem]
    simp only [ht, Set.mem_setOf_eq]
    have := periodic_of S T hφp (-(g : MO S T)) (neg_mem g.2) z
    show φ (-(g : MO S T) + z) ≠ 0 ↔ φ z ≠ 0
    rw [this]
  have ht0 : μ t = 0 := h𝓕.measure_zero_of_invariant t hinv ht𝓕
  have hte : t = ∅ := by
    by_contra hne
    exact (hto.measure_pos μ (Set.nonempty_iff_ne_empty.2 hne)).ne' ht0
  funext z
  by_contra hz
  have : z ∈ t := hz
  rw [hte] at this
  exact this
end Formalism.IndefR.Fin
