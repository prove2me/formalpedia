-- Prove2me | Definitions.hex_66.hex_52.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MeasurePreservingRmulQuotMeas
-- name    : Development_AbelianVarietyTheory_Definitions_Foundations_MeasurePreservingRmulQuotMeas
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-29T02:15:34.770371+00:00
-- url     : https://prove2.me/theorems/6652cfd4-5a60-5556-b0cd-38c721872b5a
-- title:
--   Measure Preserving Rmul Quot Meas
-- statement:
--   Definitions and structural lemmas for Measure Preserving Rmul Quot Meas, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/MeasurePreservingRmulQuotMeas.lean

import Mathlib
import Definitions.hex_f4.hex_a6.Def_Development_AbelianVarietyTheory_Definitions_Foundations_AestronglyMeasurableQuotMeasureIffLift
import Definitions.hex_8b.hex_30.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsBruhatFunctionOfClosedEmbedding
import Definitions.hex_dc.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsIsQuotientMeasureOfBruhatFunction
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_22.hex_e9.Thm_Formalism_FrobeniusOrbits_Final_real
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_eb.hex_d9.Thm_Formalism_MainNotions_FamP_Large_mono
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_de.hex_5c.Thm_GlobalTheory_AdelicU_heightGL_one
import Theorems.hex_f1.hex_3d.Thm_GlobalTheory_AdelicU_height_one
import Theorems.hex_6d.hex_40.Thm_GlobalTheory_AdelicU_infEmb_tmul
import Theorems.hex_d7.hex_9e.Thm_GlobalTheory_IndefiniteRowSideFullHecke_InvariantRadonFibre_fibreIntegral_mk
import Theorems.hex_24.hex_47.Thm_GlobalTheory_SqIntRep_isInvInvariant_of_unimodular
import Theorems.hex_7b.hex_32.Thm_GlobalTheory_exists_bruhat_function_closedEmbedding
import Theorems.hex_3a.hex_f5.Thm_GlobalTheory_exists_isQuotientMeasure_of_bruhatFunction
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
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.AdelicU.heightGL_one
attribute [local simp] GlobalTheory.AdelicU.height_one
attribute [local simp] GlobalTheory.AdelicU.infEmb_tmul
attribute [local simp] GlobalTheory.IndefiniteRowSideFullHecke.InvariantRadonFibre.fibreIntegral_mk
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
open MeasureTheory Set GlobalTheory.AutomorphicL2Unitary
open scoped ENNReal NNReal Topology Pointwise
noncomputable section
namespace GlobalTheory.Orb
instance secondCountable_subgroup {H : Type*} [Group H] [TopologicalSpace H] [SecondCountableTopology H]
    (T : Subgroup H) : SecondCountableTopology T := TopologicalSpace.Subtype.secondCountableTopology (T : Set H)
section Weil
variable {H : Type} [Group H] [MeasurableSpace H] (T : Subgroup H) (dt : Measure T) (dh : Measure H)
def IsQuotMeasure (ν : Measure (Quot T)) : Prop :=
  ∀ f : H → ℝ≥0∞, Measurable f → ∫⁻ g, f g ∂dh = ∫⁻ q, ∫⁻ t : T, f (t * q.out) ∂dt ∂ν
open Classical in

def quotMeas : Measure (Quot T) := if h : ∃ ν, IsQuotMeasure T dt dh ν then h.choose else 0
def quotInt (φ : H → ℂ) : ℂ := ∫ q, descend T φ q ∂quotMeas T dt dh
def HasQuotInt (φ : H → ℂ) (c : ℂ) : Prop := Integrable (descend T φ) (quotMeas T dt dh) ∧ quotInt T dt dh φ = c
variable {T dt dh}
theorem IsQuotMeasure.quotMeas {ν : Measure (Quot T)} (h : IsQuotMeasure T dt dh ν) :
    IsQuotMeasure T dt dh (quotMeas T dt dh) := by
  have h' : ∃ ν, IsQuotMeasure T dt dh ν := ⟨ν, h⟩
  rw [Orb.quotMeas, dif_pos h']
  exact h'.choose_spec
theorem measurable_descend {X : Type*} [MeasurableSpace X] {φ : H → X} (h : LeftInv T φ) (hm : Measurable φ) :
    Measurable (descend T φ) :=
  measurable_from_quotient.2 (by rwa [show descend T φ ∘ Quotient.mk'' = φ from h.lift_descend])
variable [TopologicalSpace H] [IsTopologicalGroup H] [SecondCountableTopology H] [BorelSpace H]
theorem leftInv_lintegral [dt.IsMulRightInvariant] (f : H → ℝ≥0∞) :
    LeftInv T fun x => ∫⁻ t : T, f (t * x) ∂dt := fun s hs x => by
  simpa [mul_assoc] using lintegral_mul_right_eq_self (μ := dt) (fun t : T => f (t * x)) ⟨s, hs⟩
theorem leftInv_integral [dt.IsMulRightInvariant] (f : H → ℂ) :
    LeftInv T fun x => ∫ t : T, f (t * x) ∂dt := fun s hs x => by
  simpa [mul_assoc] using integral_mul_right_eq_self (μ := dt) (fun t : T => f (t * x)) ⟨s, hs⟩
theorem measurable_fiber [SFinite dt] {f : H → ℝ≥0∞} (hf : Measurable f) :
    Measurable fun x => ∫⁻ t : T, f (t * x) ∂dt :=
  (hf.comp ((measurable_subtype_coe.comp measurable_fst).mul measurable_snd)).lintegral_prod_left'
theorem IsQuotMeasure.eq_map {ν : Measure (Quot T)} (h : IsQuotMeasure T dt dh ν) {b : H → ℝ≥0∞}
    (hb : Measurable b) (h1 : ∀ x, ∫⁻ t : T, b (t * x) ∂dt = 1) : ν = (dh.withDensity b).map (mk T) := by
  ext A hA
  have hA' := measurable_mk hA
  rw [Measure.map_apply measurable_mk hA, withDensity_apply _ hA', ← lintegral_indicator hA',
    h _ (hb.indicator hA'), ← lintegral_indicator_one hA]
  refine lintegral_congr fun q => ?_
  have e : ∀ t : T, mk T (t * q.out) = q := fun t => (mk_mul _ _).trans (Quotient.out_eq q)
  by_cases hq : q ∈ A <;> simp [Set.indicator, e, hq, h1]
variable [LocallyCompactSpace H] [T2Space H]
theorem exists_bruhat (hT : IsClosed (T : Set H)) (dt : Measure T) [dt.IsHaarMeasure] [dt.IsMulRightInvariant] :
    ∃ b : H → ℝ≥0∞, Measurable b ∧ ∀ x, ∫⁻ t : T, b (t * x) ∂dt = 1 := by
  haveI : LocallyCompactSpace T := hT.locallyCompactSpace
  haveI := GlobalTheory.SqIntRep.isInvInvariant_of_unimodular dt
  exact GlobalTheory.exists_bruhat_function_closedEmbedding H T T.subtype hT.isClosedEmbedding_subtypeVal dt
variable (hT : IsClosed (T : Set H)) [dt.IsHaarMeasure] [dt.IsMulRightInvariant]
include hT
variable (dt dh) in

theorem isQuotMeasure_quotMeas [SFinite dh] [dh.IsMulLeftInvariant] : IsQuotMeasure T dt dh (quotMeas T dt dh) := by
  obtain ⟨b, hb, h1⟩ := exists_bruhat hT dt
  haveI : LocallyCompactSpace T := hT.locallyCompactSpace
  haveI := GlobalTheory.SqIntRep.isInvInvariant_of_unimodular dt
  have key : ∀ S : Subgroup H, S = T.subtype.range → ∃ ν : Measure (Quot S),
      ∀ f : H → ℝ≥0∞, Measurable f → ∫⁻ g, f g ∂dh = ∫⁻ q, ∫⁻ t : T, f (t * q.out) ∂dt ∂ν := by
    rintro S rfl
    exact GlobalTheory.exists_isQuotientMeasure_of_bruhatFunction H T T.subtype measurable_subtype_coe dh dt b hb h1
  obtain ⟨ν, hν⟩ := key T (T.range_subtype).symm
  exact IsQuotMeasure.quotMeas hν
variable [SFinite dh] [dh.IsMulLeftInvariant]
theorem weil_integral {f : H → ℂ} (hf : Integrable f dh) :
    (∀ᵐ q ∂quotMeas T dt dh, Integrable (fun t : T => f (t * q.out)) dt) ∧
      HasQuotInt T dt dh (fun x => ∫ t : T, f (t * x) ∂dt) (∫ g, f g ∂dh) := by
  haveI : LocallyCompactSpace T := hT.locallyCompactSpace
  obtain ⟨b, hb, h1⟩ := exists_bruhat hT dt
  have hW := isQuotMeasure_quotMeas dt dh hT
  have hν := hW.eq_map hb h1
  have hΦ : Measurable fun p : H × T => (p.2 : H) * p.1 :=
    (measurable_subtype_coe.comp measurable_snd).mul measurable_fst
  have hP : MeasurePreserving (fun p : H × T => (p.2 : H) * p.1) ((dh.withDensity b).prod dt) dh := by
    refine ⟨hΦ, Measure.ext_of_lintegral _ fun φ hφ => ?_⟩
    have hi := leftInv_lintegral (dt := dt) φ
    rw [lintegral_map hφ hΦ, lintegral_prod (fun p : H × T => φ (p.2 * p.1)) (hφ.comp hΦ).aemeasurable, hW φ hφ, hν]
    refine ((lintegral_map (measurable_descend hi (measurable_fiber hφ)) measurable_mk).trans ?_).symm
    simp only [hi.descend_mk]
  have hm := hf.1.stronglyMeasurable_mk
  set f' := hf.1.mk f
  have hff : f =ᵐ[dh] f' := hf.1.ae_eq_mk
  obtain ⟨N, hN, hNm, hN0⟩ := exists_measurable_superset_of_null hff
  have hae : ∀ᵐ q ∂quotMeas T dt dh, (fun t : T => f (t * q.out)) =ᵐ[dt] fun t : T => f' (t * q.out) := by
    have h2 := hW (N.indicator 1) (measurable_one.indicator hNm)
    rw [lintegral_indicator_one hNm, hN0] at h2
    filter_upwards [(lintegral_eq_zero_iff (measurable_descend (leftInv_lintegral (dt := dt) _)
      (measurable_fiber (measurable_one.indicator hNm)))).1 h2.symm] with q hq
    have h3 := (lintegral_eq_zero_iff (f := fun t : T => N.indicator (1 : H → ℝ≥0∞) (t * q.out))
      ((measurable_one.indicator hNm).comp (measurable_subtype_coe.mul_const _))).1 hq
    filter_upwards [h3] with t ht
    by_contra hne
    simp [Set.indicator_of_mem (hN hne)] at ht
  have hf' : Integrable f' dh := hf.congr hff
  have hI := hP.integrable_comp_of_integrable hf'
  have hi := leftInv_integral (dt := dt) f'
  have hFm : Measurable fun x => ∫ t : T, f' (t * x) ∂dt :=
    (StronglyMeasurable.integral_prod_right' (hm.comp_measurable hΦ)).measurable
  have hD := (measurable_descend hi hFm).aestronglyMeasurable (μ := (dh.withDensity b).map (mk T))
  have e : descend T (fun x => ∫ t : T, f (t * x) ∂dt) =ᵐ[quotMeas T dt dh]
      descend T fun x => ∫ t : T, f' (t * x) ∂dt := hae.mono fun q hq => integral_congr_ae hq
  refine ⟨?_, Integrable.congr ?_ e.symm, ?_⟩
  · have h2 := hW _ hm.measurable.enorm
    have h3 := ae_lt_top (measurable_descend (leftInv_lintegral (dt := dt) _) (measurable_fiber hm.measurable.enorm))
      (h2 ▸ hf'.2.ne :)
    filter_upwards [hae, h3] with q hq h4
    exact Integrable.congr ⟨(hm.comp_measurable (measurable_subtype_coe.mul_const _)).aestronglyMeasurable, h4⟩ hq.symm
  · rw [hν, integrable_map_measure hD measurable_mk.aemeasurable]
    exact hI.integral_prod_left.congr (.of_forall fun x => (hi.descend_mk x).symm)
  · rw [quotInt, integral_congr_ae e, hν, integral_map measurable_mk.aemeasurable hD, integral_congr_ae hff]
    conv_rhs => rw [← hP.map_eq, integral_map hΦ.aemeasurable hm.aestronglyMeasurable]
    simp only [hi.descend_mk]
    exact (integral_prod _ hI).symm
theorem hasQuotInt_of_finite [IsFiniteMeasure dt] {φ : H → ℂ} (hi : LeftInv T φ) (hφ : Integrable φ dh) :
    HasQuotInt T dt dh φ ((∫ g, φ g ∂dh) / dt.real univ) := by
  have h0 : (dt.real univ : ℂ) ≠ 0 := by
    exact_mod_cast ENNReal.toReal_ne_zero.2 ⟨(isOpen_univ.measure_pos dt univ_nonempty).ne', measure_ne_top _ _⟩
  have h := (weil_integral (dt := dt) hT hφ).2
  have e : (fun x => ∫ t : T, φ (t * x) ∂dt) = fun x => (dt.real univ : ℂ) * φ x := funext fun x => by
    simp [fun t : T => hi t t.2 x]
  rw [e] at h
  refine ⟨(integrable_const_mul_iff (IsUnit.mk0 _ h0) _).1 h.1, ?_⟩
  rw [eq_div_iff h0, ← h.2, mul_comm]
  exact (integral_const_mul _ _).symm
end Weil
section Transport
variable {H H' : Type} [Group H] [Group H'] [TopologicalSpace H] [TopologicalSpace H']
def subEquiv (e : H ≃ₜ* H') {T : Subgroup H} {T' : Subgroup H'} (h : ∀ x, e x ∈ T' ↔ x ∈ T) : T ≃ₜ* T' where
  toFun t := ⟨e t, (h _).2 t.2⟩
  invFun t := ⟨e.symm t, (h _).1 (by rw [e.apply_symm_apply]; exact t.2)⟩
  left_inv t := Subtype.ext (e.symm_apply_apply _)
  right_inv t := Subtype.ext (e.apply_symm_apply _)
  map_mul' s t := Subtype.ext (map_mul e _ _)
  continuous_toFun := (e.continuous.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (e.symm.continuous.comp continuous_subtype_val).subtype_mk _
def quotMap (e : H ≃ₜ* H') {T : Subgroup H} {T' : Subgroup H'} (h : ∀ x, e x ∈ T' ↔ x ∈ T) : Quot T → Quot T' :=
  Quotient.map' e fun x y hxy => by
    rw [QuotientGroup.rightRel_apply] at hxy ⊢
    simpa using (h _).2 hxy
variable [IsTopologicalGroup H] [SecondCountableTopology H] [LocallyCompactSpace H] [T2Space H] [MeasurableSpace H]
  [BorelSpace H] [IsTopologicalGroup H'] [SecondCountableTopology H'] [LocallyCompactSpace H'] [T2Space H']
  [MeasurableSpace H'] [BorelSpace H'] (e : H ≃ₜ* H') {T : Subgroup H} {T' : Subgroup H'}
  (h : ∀ x, e x ∈ T' ↔ x ∈ T) (hT : IsClosed (T : Set H)) (dt : Measure T) [dt.IsHaarMeasure]
  [dt.IsMulRightInvariant] (dh : Measure H) [SFinite dh] [dh.IsMulLeftInvariant]
omit [SecondCountableTopology H] [LocallyCompactSpace H] [T2Space H] [SecondCountableTopology H']
  [LocallyCompactSpace H'] [T2Space H'] in

instance isMulRightInvariant_map (μ : Measure H) [μ.IsMulRightInvariant] : (μ.map e).IsMulRightInvariant :=
  ⟨fun g => by
    have he : Measurable e := (map_continuous e).measurable
    rw [Measure.map_map (measurable_mul_const g) he]
    conv_rhs => rw [← map_mul_right_eq_self μ (e.symm g)]
    rw [Measure.map_map he (measurable_mul_const _)]
    congr 1
    ext x
    simp⟩
end Transport
section Orbital
variable {H : Type} [Group H]
abbrev cent (γ : H) : Subgroup H := Subgroup.centralizer {γ}
def conjFn (γ : H) (f : H → ℂ) : H → ℂ := fun x => f (x⁻¹ * γ * x)
theorem mem_cent {γ t : H} : t ∈ cent γ ↔ t * γ = γ * t := Subgroup.mem_centralizer_singleton_iff
theorem leftInv_conjFn {γ : H} {T : Subgroup H} (h : T ≤ cent γ) (f : H → ℂ) : LeftInv T (conjFn γ f) :=
  fun t ht x => by
    have : (t * x)⁻¹ * γ * (t * x) = x⁻¹ * (t⁻¹ * (γ * t)) * x := by group
    rw [conjFn, this, ← mem_cent.1 (h ht), inv_mul_cancel_left, conjFn]
def IsProperOrbit [TopologicalSpace H] (T : Subgroup H) (γ : H) : Prop :=
  ∀ K : Set H, IsCompact K → ∃ C : Set H, IsCompact C ∧ ∀ x, x⁻¹ * γ * x ∈ K → ∃ t ∈ T, t * x ∈ C
variable [MeasurableSpace H]
def orbInt (dh : Measure H) (γ : H) (dt : Measure (cent γ)) (f : H → ℂ) : ℂ := quotInt (cent γ) dt dh (conjFn γ f)
def HasOrbInt (dh : Measure H) (γ : H) (dt : Measure (cent γ)) (f : H → ℂ) (c : ℂ) : Prop :=
  HasQuotInt (cent γ) dt dh (conjFn γ f) c
def wOrbInt (T : Subgroup H) (dt : Measure T) (dh : Measure H) (γ : H) (b f : H → ℂ) : ℂ :=
  quotInt T dt dh fun x => b x * conjFn γ f x
variable {dh : Measure H} {γ : H} {dt : Measure (cent γ)} {f f' : H → ℂ} {c c' : ℂ}
variable [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H]
omit [MeasurableSpace H] in

theorem isClosed_cent (γ : H) : IsClosed (cent γ : Set H) := by
  rw [show (cent γ : Set H) = {t | t * γ = γ * t} from Set.ext fun _ => mem_cent]
  exact isClosed_eq (by fun_prop) (by fun_prop)
variable [LocallyCompactSpace H] [SecondCountableTopology H] [BorelSpace H] [dh.IsHaarMeasure] [dt.IsHaarMeasure]
  [dt.IsMulRightInvariant]
theorem hasOrbInt_of_finite [IsFiniteMeasure dt] (hf : Integrable (conjFn γ f) dh) :
    HasOrbInt dh γ dt f ((∫ x, f (x⁻¹ * γ * x) ∂dh) / dt.real univ) :=
  hasQuotInt_of_finite (isClosed_cent γ) (leftInv_conjFn le_rfl f) hf
omit [MeasurableSpace H] [IsTopologicalGroup H] [T2Space H] [LocallyCompactSpace H] [SecondCountableTopology H]
  [BorelSpace H] in

def centEquiv {H' : Type} [Group H'] [TopologicalSpace H'] (e : H ≃ₜ* H') (γ : H) {γ' : H'} (h : e γ = γ') :
    cent γ ≃ₜ* cent γ' :=
  subEquiv e fun x => by rw [mem_cent, mem_cent, ← h, ← map_mul, ← map_mul, e.injective.eq_iff]
omit [MeasurableSpace H] [T2Space H] [LocallyCompactSpace H] [SecondCountableTopology H] [BorelSpace H] in

def conjEquiv (g : H) : H ≃ₜ* H :=
  { MulAut.conj g with
    continuous_toFun := (continuous_const.mul continuous_id).mul continuous_const
    continuous_invFun := (continuous_const.mul continuous_id).mul continuous_const }
example [CompactSpace H] : HasOrbInt dh γ dt 1 (dh.real univ / dt.real univ) := by
  haveI : CompactSpace (cent γ) := isCompact_iff_compactSpace.1 (isClosed_cent γ).isCompact
  simpa using hasOrbInt_of_finite (dh := dh) (dt := dt) (f := 1) (integrable_const (1 : ℂ))
end Orbital
end GlobalTheory.Orb


