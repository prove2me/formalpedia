-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.Lap.Transport.aaFun_data
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-30T15:49:40.276336+00:00
-- url     : https://prove2.me/submissions/243a3173-a115-4098-82d8-5f7a7f05f943

import Definitions.hex_90.hex_c8.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_EquivariantL2Space
import Definitions.hex_9a.hex_02.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_Unique
import Definitions.hex_39.hex_70.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_CasimirCoefficients_ToMKMulInv
import Definitions.hex_2e.hex_9c.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_TransportGeo
import Definitions.hex_b8.hex_f7.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_JHaarSF
import Definitions.hex_03.hex_28.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CompactGroupHaarExists
import Definitions.hex_d0.hex_47.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OppositeWeylSubgroupClosed
import Definitions.hex_ad.hex_ba.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UnipotentHeisenbergDecomposition
import Definitions.hex_cd.hex_9b.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_Transport
import Theorems.hex_1e.hex_9b.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_Transport_uw_closedSubgroup
import Theorems.hex_e3.hex_3b.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_Transport_n_closedSubgroup
import Theorems.hex_d8.hex_af.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_Transport_haar_unique
import Theorems.hex_91.hex_ab.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_Transport_haar_conj
import Theorems.hex_ee.hex_e4.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_Transport_conj_data
import Theorems.hex_76.hex_c0.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_Transport_pi_conj
import Theorems.hex_83.hex_fa.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_first_eq_one
import Theorems.hex_41.hex_66.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_last_eq_zero
import Theorems.hex_b4.hex_49.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_restriction_zero
import Theorems.hex_91.hex_90.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_first_eq_zero
import Theorems.hex_19.hex_e8.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_last
import Theorems.hex_fa.hex_ca.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_restriction_zero
import Theorems.hex_31.hex_23.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_F
import Theorems.hex_b8.hex_32.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_L
import Theorems.hex_45.hex_b8.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_res
import Theorems.hex_d2.hex_5c.Thm_Formalism_FourierDecayAlt_P_unipotent_haar_exists
import Theorems.hex_40.hex_8d.Thm_Formalism_FourierDecayAlt_P_weyl_haar_exists
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_3d.hex_dd.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_TransportGeo_conj_data
import Theorems.hex_6f.hex_6a.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_TransportGeo_pi_conj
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
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.base_vector_first_eq_one
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.base_vector_last_eq_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.base_vector_restriction_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.dual_base_vector_first_eq_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.dual_base_vector_last
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.dual_base_vector_restriction_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.lift_F
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.lift_L
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.lift_res
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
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
open MeasureTheory Matrix
open scoped InnerProductSpace NNReal ENNReal
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Lap
open Formalism.QuantumDeterminants
open ReciprocityTheory.ChartRestriction.DS.Lap.Transport
namespace ReciprocityTheory.ChartRestriction.DS.Lap.Transport
theorem _root_.solution {k r : ℕ} {u : Fin k → ℝ}
    {Vp Vp' : Type} [NormedAddCommGroup Vp] [InnerProductSpace ℂ Vp] [CompleteSpace Vp]
    [NormedAddCommGroup Vp'] [InnerProductSpace ℂ Vp'] [CompleteSpace Vp']
    {z z' : Fin (2 * r + k + 1) → ℂ} {c c' : Fin r → ℂ} {π : Mat k r → (Vp →L[ℂ] Vp)}
    {π' : Mat k r → (Vp' →L[ℂ] Vp')} {μW μN μW' μN' : Measure (Mt k r)}
    (hB : IsBData z c u π μW μN) (hB' : IsBData z' c' u π' μW' μN') :
    ∃ (a : Mat k r) (U : Vp ≃ₗᵢ[ℂ] Vp') (κ : ℝ), a ∈ UH (Hpk k r) ∧ 0 < κ ∧
      ∀ (ε : Fin (2 * r + k + 1) → Bool) (Λ : Fin (2 * r + k + 1) → ℝ) (T : S7.KType ε Λ)
        (μ : Fin (2 * r + k + 1) → ℤ) (P : Mat k r) (v₁ v₂ : T.V) (ξ : Vp) (x₀ x : Mat k r),
        aaFun T μ P μW' μN' (Formalism.MainNotions.S.psiGen k r z' c') π' v₁ v₂ (U ξ) x₀ x =
          κ • U (aaFun T μ P μW μN (Formalism.MainNotions.S.psiGen k r z c) π v₁ v₂ ξ (a⁻¹ * x₀) (a⁻¹ * x)) := by
  obtain ⟨hz, hT, hc, hπ, hW, hN⟩ := hB
  obtain ⟨hz', hT', hc', hπ', hW', hN'⟩ := hB'
  obtain ⟨a, ha, had, hUW, hNN, hψ, hfr⟩ := conj_data hz hT hc hz' hT' hc'
  obtain ⟨U, hU⟩ := pi_conj had hz hT hz' hT' hUW hfr hπ hπ'
  obtain ⟨κW, hκW, hWeq⟩ := haar_unique (uw_closedSubgroup k r z')
    (Formalism.FourierDecayAlt.P.weyl_haar_exists k r z' hz' hT') (haar_conj had hUW hW) hW'
  obtain ⟨κN, hκN, hNeq⟩ := haar_unique (n_closedSubgroup k r)
    (Formalism.FourierDecayAlt.P.unipotent_haar_exists k r) (haar_conj had hNN hN) hN'
  have : SigmaFinite μW := hW.1
  have : SigmaFinite μN := hN.1
  have : SigmaFinite μW' := hW'.1
  have : SigmaFinite μN' := hN'.1
  let e := conjEquiv a had
  have he : ∀ y, e y = conjM a y := fun _ => rfl
  have hinvW := (uw_closedSubgroup k r z).inv_mem
  refine ⟨a, U, (κW * κN)⁻¹, ha, by positivity, ?_⟩
  intro ε Λ T μ P v₁ v₂ ξ x₀ x
  have hprod : (Measure.map (conjM a) μW).prod (Measure.map (conjM a) μN) =
      Measure.map (Prod.map (conjM a) (conjM a)) (μW.prod μN) :=
    Measure.map_prod_map μW μN e.measurable e.measurable
  rw [hWeq, hNeq, Measure.prod_smul_left, Measure.prod_smul_right, smul_smul] at hprod
  have hWae : ∀ᵐ y ∂μW, Matrix.of y ∈ UWset k r z := by
    rw [ae_iff]; simpa using hW.2.2.1
  have hNae : ∀ᵐ y ∂μN, Matrix.of y ∈ Nset k r := by
    rw [ae_iff]; simpa using hN.2.2.1
  have hpae : ∀ᵐ p ∂(μW.prod μN), Matrix.of p.1 ∈ UWset k r z ∧ Matrix.of p.2 ∈ Nset k r :=
    (Measure.quasiMeasurePreserving_fst.ae hWae).and (Measure.quasiMeasurePreserving_snd.ae hNae)
  have hE : MeasurableEmbedding (Prod.map (conjM (k := k) (r := r) a) (conjM a)) :=
    (MeasurableEquiv.prodCongr e e).measurableEmbedding
  have hmain : ((ENNReal.ofReal κW * ENNReal.ofReal κN).toReal) •
      aaFun T μ P μW' μN' (Formalism.MainNotions.S.psiGen k r z' c') π' v₁ v₂ (U ξ) x₀ x =
      U (aaFun T μ P μW μN (Formalism.MainNotions.S.psiGen k r z c) π v₁ v₂ ξ (a⁻¹ * x₀) (a⁻¹ * x)) := by
    unfold aaFun sInt
    have hUint : ∀ f : Mt k r × Mt k r → Vp,
        ∫ p, U (f p) ∂(μW.prod μN) = U (∫ p, f p ∂(μW.prod μN)) :=
      fun f => U.toLinearIsometry.integral_comp_comm f
    rw [← integral_smul_measure, hprod, hE.integral_map, ← hUint]
    refine integral_congr_ae ?_
    filter_upwards [hpae] with p hp
    have hof : ∀ y : Mt k r, Matrix.of (conjM a y) = a * Matrix.of y * a⁻¹ := fun _ => rfl
    simp only [Prod.map_fst, Prod.map_snd, hof, LinearIsometryEquiv.map_smul]
    have hmat : x₀⁻¹ * (a * Matrix.of p.1 * a⁻¹ * (a * Matrix.of p.2 * a⁻¹) * x) =
        (a⁻¹ * x₀)⁻¹ * (Matrix.of p.1 * Matrix.of p.2 * (a⁻¹ * x)) := by
      rw [Matrix.mul_inv_rev, Matrix.nonsing_inv_nonsing_inv a had]
      simp only [Matrix.mul_assoc, Matrix.nonsing_inv_mul_cancel_left _ _ had]
    have hinv : (a * Matrix.of p.1 * a⁻¹)⁻¹ = a * (Matrix.of p.1)⁻¹ * a⁻¹ := by
      rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, Matrix.nonsing_inv_nonsing_inv a had, Matrix.mul_assoc]
    rw [hmat]
    congr 1
    unfold chiInv
    rw [hψ _ hp.2, hinv, hU _ (hinvW _ hp.1), LinearIsometryEquiv.map_smul]
  have hc0 : (ENNReal.ofReal κW * ENNReal.ofReal κN).toReal = κW * κN := by
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hκW.le, ENNReal.toReal_ofReal hκN.le]
  rw [hc0] at hmain
  rw [← hmain, smul_smul, inv_mul_cancel₀ (by positivity), one_smul]
end ReciprocityTheory.ChartRestriction.DS.Lap.Transport
