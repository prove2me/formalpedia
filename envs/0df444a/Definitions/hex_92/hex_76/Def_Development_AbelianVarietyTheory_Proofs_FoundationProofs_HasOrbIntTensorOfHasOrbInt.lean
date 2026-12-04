-- Prove2me | Definitions.hex_92.hex_76.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HasOrbIntTensorOfHasOrbInt
-- name    : Development_AbelianVarietyTheory_Proofs_FoundationProofs_HasOrbIntTensorOfHasOrbInt
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-03T11:04:13.285764+00:00
-- url     : https://prove2.me/theorems/9276b0b0-8ca9-5f63-babe-d40f5c44d316
-- title:
--   Has Orb Int Tensor Of Has Orb Int
-- statement:
--   Definitions and structural lemmas for Has Orb Int Tensor Of Has Orb Int, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/HasOrbIntTensorOfHasOrbInt.lean

import Mathlib
import Definitions.hex_ab.hex_57.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsAuxiliaryPlaceNotMemFinset
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_5b.hex_60.Thm_Formalism_FrobeniusOrbits_Galois_exists_lift
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_eb.hex_d9.Thm_Formalism_MainNotions_FamP_Large_mono
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_a7.hex_c5.Thm_Formalism_MainNotions_WeightAlgebra_DomAt_mono
import Theorems.hex_f9.hex_da.Thm_Formalism_MainNotions_WeightFamilies_PointsLemma_mono
import Theorems.hex_31.hex_bc.Thm_Formalism_MainNotions_WeightFamilies_QBoundFamilyGivenPolynomials_mono
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_3c.hex_76.Thm_GlobalTheory_AdelicU_embOverOf_val
import Theorems.hex_de.hex_5c.Thm_GlobalTheory_AdelicU_heightGL_one
import Theorems.hex_f1.hex_3d.Thm_GlobalTheory_AdelicU_height_one
import Theorems.hex_6d.hex_40.Thm_GlobalTheory_AdelicU_infEmb_tmul
import Theorems.hex_b0.hex_b7.Thm_GlobalTheory_AdelicU_restrictedEquiv_apply
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_d7.hex_9e.Thm_GlobalTheory_IndefiniteRowSideFullHecke_InvariantRadonFibre_fibreIntegral_mk
import Theorems.hex_93.hex_37.Thm_GlobalTheory_LocalLattice_hermPairing_apply
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_7b.hex_f0.Thm_GlobalTheory_RestrMeas_normHaar_self
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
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
import Theorems.hex_e4.hex_dd.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_add
import Theorems.hex_42.hex_b8.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_cc
import Theorems.hex_fd.hex_07.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_eq_zero
import Theorems.hex_6f.hex_10.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_intCast
import Theorems.hex_cb.hex_3e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_inv
import Theorems.hex_6c.hex_e1.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_mul
import Theorems.hex_88.hex_d7.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_natCast
import Theorems.hex_b2.hex_3f.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_neg
import Theorems.hex_dd.hex_5b.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_one
import Theorems.hex_c7.hex_78.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_sub
import Theorems.hex_1d.hex_5e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_zero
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
attribute [local simp] GlobalTheory.AdelicU.embOverOf_val
attribute [local simp] GlobalTheory.AdelicU.heightGL_one
attribute [local simp] GlobalTheory.AdelicU.height_one
attribute [local simp] GlobalTheory.AdelicU.infEmb_tmul
attribute [local simp] GlobalTheory.AdelicU.restrictedEquiv_apply
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk
attribute [local simp] GlobalTheory.IndefiniteRowSideFullHecke.InvariantRadonFibre.fibreIntegral_mk
attribute [local simp] GlobalTheory.LocalLattice.hermPairing_apply
attribute [local simp] GlobalTheory.RestrMeas.normHaar_self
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
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_add
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_cc
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_eq_zero
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_intCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_inv
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_mul
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_natCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_neg
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_one
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_sub
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_zero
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
open MeasureTheory Set Filter GlobalTheory.AutomorphicL2Unitary GlobalTheory.RestrMeas
open scoped ENNReal NNReal Topology Pointwise
noncomputable section
namespace GlobalTheory.Orb
section Local
variable {H : Type} [Group H] [MeasurableSpace H] [TopologicalSpace H] [IsTopologicalGroup H]
  [SecondCountableTopology H] [BorelSpace H] [LocallyCompactSpace H] [T2Space H] {T : Subgroup H} {dt : Measure T}
  {dh : Measure H} (hT : IsClosed (T : Set H)) [dt.IsHaarMeasure] [dt.IsMulRightInvariant] [SFinite dh]
  [dh.IsMulLeftInvariant]
include hT
theorem HasQuotInt.exists_lift {φ : H → ℂ} {c : ℂ} (h : HasQuotInt T dt dh φ c) (hi : LeftInv T φ) :
    ∃ f : H → ℂ, Integrable f dh ∧ ∫ x, f x ∂dh = c ∧
      ∀ x, Integrable (fun t : T => f (t * x)) dt ∧ ∫ t : T, f (t * x) ∂dt = φ x := by
  obtain ⟨b, hb, h1⟩ := exists_bruhat hT dt
  have hm : ∀ x, Measurable fun t : T => b (t * x) := fun x => hb.comp (measurable_subtype_coe.mul_const _)
  have hlt : ∀ x, ∀ᵐ t : T ∂dt, b (t * x) < ∞ := fun x => ae_lt_top (hm x) (by simp [h1])
  have hb' : Measurable fun x => (b x).toNNReal := hb.ennreal_toNNReal
  have hν := (isQuotMeasure_quotMeas dt dh hT).eq_map (b := fun x => (b x).toNNReal) hb'.coe_nnreal_ennreal
    fun x => by
      rw [← h1 x]
      exact lintegral_congr_ae ((hlt x).mono fun t ht => ENNReal.coe_toNNReal ht.ne)
  obtain ⟨h2, h3⟩ := h
  rw [quotInt, hν, integral_map measurable_mk.aemeasurable (hν ▸ h2.1)] at h3
  rw [hν] at h2
  replace h2 := h2.comp_measurable measurable_mk
  have e : descend T φ ∘ mk T = φ := hi.lift_descend
  rw [e, integrable_withDensity_iff_integrable_smul hb'] at h2
  simp only [hi.descend_mk] at h3
  rw [integral_withDensity_eq_integral_smul hb'] at h3
  refine ⟨_, h2, h3, fun x => ?_⟩
  simp only [fun t : T => hi t t.2 x, NNReal.smul_def]
  refine ⟨(integrable_toReal_of_lintegral_ne_top (hm x).aemeasurable (by simp [h1])).smul_const _, ?_⟩
  rw [integral_smul_const]
  exact (congrArg (· • φ x) ((integral_toReal (hm x).aemeasurable (hlt x)).trans (by simp [h1]))).trans (one_smul ℝ _)
end Local
section Two
variable {H H₁ H₂ : Type} [Group H] [MeasurableSpace H] [TopologicalSpace H] [IsTopologicalGroup H]
  [SecondCountableTopology H] [BorelSpace H] [LocallyCompactSpace H] [T2Space H]
  [Group H₁] [MeasurableSpace H₁] [TopologicalSpace H₁] [IsTopologicalGroup H₁]
  [SecondCountableTopology H₁] [BorelSpace H₁] [LocallyCompactSpace H₁] [T2Space H₁]
  [Group H₂] [MeasurableSpace H₂] [TopologicalSpace H₂] [IsTopologicalGroup H₂]
  [SecondCountableTopology H₂] [BorelSpace H₂] [LocallyCompactSpace H₂] [T2Space H₂]
  {T : Subgroup H} {T₁ : Subgroup H₁} {T₂ : Subgroup H₂} {dt₁ : Measure T₁} {dt₂ : Measure T₂}
  {dh₁ : Measure H₁} {dh₂ : Measure H₂} [dt₁.IsHaarMeasure] [dt₁.IsMulRightInvariant] [dt₂.IsHaarMeasure]
  [dt₂.IsMulRightInvariant] [SFinite dh₁] [dh₁.IsMulLeftInvariant] [SFinite dh₂] [dh₂.IsMulLeftInvariant]
  {φ₁ : H₁ → ℂ} {φ₂ : H₂ → ℂ} {c₁ c₂ : ℂ}
theorem HasQuotInt.mul_of_measurePreserving (hT : IsClosed (T : Set H)) (hT₁ : IsClosed (T₁ : Set H₁))
    (hT₂ : IsClosed (T₂ : Set H₂)) {dt : Measure T} {dh : Measure H} [dt.IsHaarMeasure] [dt.IsMulRightInvariant]
    [SFinite dh] [dh.IsMulLeftInvariant] {p : H →* H₁ × H₂} {q : T → T₁ × T₂}
    (hq : ∀ t : T, p t = (((q t).1 : H₁), ((q t).2 : H₂))) (mp : MeasurePreserving p dh (dh₁.prod dh₂))
    (mq : MeasurePreserving q dt (dt₁.prod dt₂)) (i₁ : LeftInv T₁ φ₁) (i₂ : LeftInv T₂ φ₂)
    (h₁ : HasQuotInt T₁ dt₁ dh₁ φ₁ c₁) (h₂ : HasQuotInt T₂ dt₂ dh₂ φ₂ c₂) :
    HasQuotInt T dt dh (fun x => φ₁ (p x).1 * φ₂ (p x).2) (c₁ * c₂) := by
  haveI : LocallyCompactSpace T₁ := hT₁.locallyCompactSpace
  haveI : LocallyCompactSpace T₂ := hT₂.locallyCompactSpace
  obtain ⟨f₁, a₁, rfl, b₁⟩ := h₁.exists_lift hT₁ i₁
  obtain ⟨f₂, a₂, rfl, b₂⟩ := h₂.exists_lift hT₂ i₂
  have hi := a₁.mul_prod a₂
  convert (weil_integral (dt := dt) hT (mp.integrable_comp_of_integrable hi)).2 using 1
  · funext x
    have hj := (b₁ (p x).1).1.mul_prod (b₂ (p x).2).1
    rw [← (b₁ _).2, ← (b₂ _).2, ← integral_prod_mul, ← mq.map_eq,
      integral_map mq.aemeasurable (mq.map_eq ▸ hj.aestronglyMeasurable)]
    simp [hq]
  · rw [← integral_prod_mul, ← mp.map_eq, integral_map mp.aemeasurable (mp.map_eq ▸ hi.aestronglyMeasurable)]
    rfl
omit [MeasurableSpace H₁] [IsTopologicalGroup H₁] [SecondCountableTopology H₁] [BorelSpace H₁] [LocallyCompactSpace H₁]
  [T2Space H₁] [MeasurableSpace H₂] [IsTopologicalGroup H₂] [SecondCountableTopology H₂] [BorelSpace H₂]
  [LocallyCompactSpace H₂] [T2Space H₂] in

def prodSub {U : Subgroup (H₁ × H₂)} (h : ∀ x, x ∈ U ↔ x.1 ∈ T₁ ∧ x.2 ∈ T₂) : T₁ × T₂ ≃ₜ* U where
  toFun t := ⟨(t.1, t.2), (h _).2 ⟨t.1.2, t.2.2⟩⟩
  invFun t := (⟨t.1.1, ((h _).1 t.2).1⟩, ⟨t.1.2, ((h _).1 t.2).2⟩)
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  continuous_toFun := Continuous.subtype_mk (by fun_prop) _
  continuous_invFun := (Continuous.subtype_mk (by fun_prop) _).prodMk (Continuous.subtype_mk (by fun_prop) _)
theorem HasQuotInt.prod (hT₁ : IsClosed (T₁ : Set H₁)) (hT₂ : IsClosed (T₂ : Set H₂)) {U : Subgroup (H₁ × H₂)}
    (h : ∀ x, x ∈ U ↔ x.1 ∈ T₁ ∧ x.2 ∈ T₂) (i₁ : LeftInv T₁ φ₁) (i₂ : LeftInv T₂ φ₂)
    (h₁ : HasQuotInt T₁ dt₁ dh₁ φ₁ c₁) (h₂ : HasQuotInt T₂ dt₂ dh₂ φ₂ c₂) :
    HasQuotInt U ((dt₁.prod dt₂).map (prodSub h)) (dh₁.prod dh₂) (fun x => φ₁ x.1 * φ₂ x.2) (c₁ * c₂) := by
  haveI : LocallyCompactSpace T₁ := hT₁.locallyCompactSpace
  haveI : LocallyCompactSpace T₂ := hT₂.locallyCompactSpace
  have hU : IsClosed (U : Set (H₁ × H₂)) := by
    rw [show (U : Set (H₁ × H₂)) = (T₁ : Set H₁) ×ˢ (T₂ : Set H₂) from Set.ext h]
    exact hT₁.prod hT₂
  exact HasQuotInt.mul_of_measurePreserving hU hT₁ hT₂ (p := MonoidHom.id _) (q := (prodSub h).symm) (fun _ => rfl)
    (MeasurePreserving.id _)
    ⟨(map_continuous _).measurable, (prodSub h).toHomeomorph.toMeasurableEquiv.map_symm_map⟩ i₁ i₂ h₁ h₂
omit [MeasurableSpace H₁] [IsTopologicalGroup H₁] [SecondCountableTopology H₁] [BorelSpace H₁] [LocallyCompactSpace H₁]
  [T2Space H₁] [MeasurableSpace H₂] [IsTopologicalGroup H₂] [SecondCountableTopology H₂] [BorelSpace H₂]
  [LocallyCompactSpace H₂] [T2Space H₂] [TopologicalSpace H₁] [TopologicalSpace H₂] in

theorem mem_cent_prod (γ₁ : H₁) (γ₂ : H₂) (x : H₁ × H₂) : x ∈ cent (γ₁, γ₂) ↔ x.1 ∈ cent γ₁ ∧ x.2 ∈ cent γ₂ := by
  simp only [mem_cent, Prod.ext_iff, Prod.fst_mul, Prod.snd_mul]
end Two
section Restricted
variable {X W V : Type} {Ya : W → Type} {Yf : V → Type} [Fintype W] [Countable V]
  [Group X] [MeasurableSpace X] [TopologicalSpace X] [IsTopologicalGroup X]
  [SecondCountableTopology X] [BorelSpace X] [LocallyCompactSpace X] [T2Space X]
  [∀ w, Group (Ya w)] [∀ w, MeasurableSpace (Ya w)] [∀ w, TopologicalSpace (Ya w)] [∀ w, IsTopologicalGroup (Ya w)]
  [∀ w, SecondCountableTopology (Ya w)] [∀ w, BorelSpace (Ya w)] [∀ w, LocallyCompactSpace (Ya w)]
  [∀ w, T2Space (Ya w)]
  [∀ v, Group (Yf v)] [∀ v, MeasurableSpace (Yf v)] [∀ v, TopologicalSpace (Yf v)] [∀ v, IsTopologicalGroup (Yf v)]
  [∀ v, SecondCountableTopology (Yf v)] [∀ v, BorelSpace (Yf v)] [∀ v, LocallyCompactSpace (Yf v)]
  [∀ v, T2Space (Yf v)]
  {pa : ∀ w, X →* Ya w} {pf : ∀ v, X →* Yf v} {K : ∀ v, Subgroup (Yf v)} {μa : ∀ w, Measure (Ya w)}
  {μf : ∀ v, Measure (Yf v)} {μ : Measure X} {T : Subgroup X} {Ta : ∀ w, Subgroup (Ya w)} {Tf : ∀ v, Subgroup (Yf v)}
  {qa : ∀ w, T →* Ta w} {qf : ∀ v, T →* Tf v} {dta : ∀ w, Measure (Ta w)} {dtf : ∀ v, Measure (Tf v)} {dt : Measure T}
end Restricted
section Adelic
open GlobalTheory.AdelicU NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {n : ℕ}
  {J : Matrix (Fin n) (Fin n) E} {L : Submodule (𝓞 E) (Fin n → E)} [Submodule.IsLattice E L]
  {μa : ∀ w, Measure (GArch σ J w)} {μf : ∀ v, Measure (GLoc σ J v)} {μ : Measure (GAd σ J)} {γ : GAd σ J}
  {dta : ∀ w, Measure (cent (projArch σ J w γ))} {dtf : ∀ v, Measure (cent (proj σ J v γ))} {dt : Measure (cent γ)}
  {fa : ∀ w, GArch σ J w → ℂ} {ff : ∀ v, GLoc σ J v → ℂ}
omit [Submodule.IsLattice E L] in

example (v : HeightOneSpectrum (𝓞 F)) : {x | x⁻¹ * proj σ J v 1 * x ∈ stabLoc σ J L v} =
    (cent (proj σ J v 1) : Set (GLoc σ J v)) * (stabLoc σ J L v : Set (GLoc σ J v)) :=
  Set.ext fun x => iff_of_true (by simp) ⟨x, mem_cent.2 (by simp), 1, one_mem _, mul_one x⟩
end Adelic
end GlobalTheory.Orb


