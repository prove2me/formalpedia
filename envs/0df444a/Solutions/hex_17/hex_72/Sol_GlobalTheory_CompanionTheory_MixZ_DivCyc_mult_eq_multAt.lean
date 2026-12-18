-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.MixZ.DivCyc.mult_eq_multAt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T20:30:55.63293+00:00
-- url     : https://prove2.me/submissions/b2c31465-3f94-4682-bc20-0cdf92a2dca1

import Mathlib
import Definitions.hex_fa.hex_0c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsSmoothHermCombLine
import Definitions.hex_ff.hex_80.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_CoheightEqOneOfDimClosure
import Definitions.hex_db.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsLineBundleSectionsGenerateIdealSheaf
import Definitions.hex_39.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClosedSubschemeModLProjective
import Definitions.hex_45.hex_19.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DimOfIsArithVar
import Definitions.hex_20.hex_bc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PointIdealMultiprojectivePrime
import Definitions.hex_cc.hex_f4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SpecializesIffPointIdealLe
import Definitions.hex_62.hex_27.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MultiprojectivePrimeEqPointIdeal
import Definitions.hex_c2.hex_e1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DictExistsPtIdealEqBot
import Definitions.hex_aa.hex_78.Def_GroundTheory_HeightsAndTheta_Heights_HeightComparison_POrbitChartMult
import Definitions.hex_ed.hex_83.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CoordinateDivisorMultiplicitySum
import Theorems.hex_7d.hex_81.Thm_GlobalTheory_CompanionTheory_MixZ_DivCyc_eps_X_chart
import Theorems.hex_6b.hex_a1.Thm_GlobalTheory_CompanionTheory_MixZ_DivCyc_eps_surjective
import Theorems.hex_9d.hex_8b.Thm_GlobalTheory_CompanionTheory_MixZ_DivCyc_gam_of_form
import Theorems.hex_f1.hex_4f.Thm_GlobalTheory_CompanionTheory_MixZ_DivCyc_form_mem_iff
import Theorems.hex_9a.hex_2c.Thm_GlobalTheory_CompanionTheory_MixZ_DivCyc_gam_eq_zero_iff
import Theorems.hex_64.hex_61.Thm_GlobalTheory_CompanionTheory_MixZ_DivCyc_map_eps_ptIdeal
import Theorems.hex_6a.hex_05.Thm_GlobalTheory_CompanionTheory_MixZ_DivCyc_germ_sec
import Theorems.hex_e0.hex_1f.Thm_GlobalTheory_CompanionTheory_MixZ_DivCyc_length_stalk
import Theorems.hex_80.hex_8d.Thm_GlobalTheory_CompanionTheory_MixZ_DivCyc_localQuot_congr
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_58.hex_6b.Thm_Formalism_L2_Pj_FrCov_Rl_map
import Theorems.hex_d6.hex_7c.Thm_GlobalTheory_Cartier_mult_divOfSec
import Theorems.hex_83.hex_4b.Thm_GlobalTheory_CompanionTheory_MPDict_Spec_X_mem_ptIdeal_iff
import Theorems.hex_dc.hex_e8.Thm_GlobalTheory_CompanionTheory_MPDict_Spec_mem_mchart_ptChart
import Theorems.hex_9f.hex_3e.Thm_GlobalTheory_CompanionTheory_MPDict_Spec_ptCoord_ne_zero_iff
import Theorems.hex_49.hex_c5.Thm_GlobalTheory_CompanionTheory_MPDict_isMultiProjPrime_ptIdeal
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_05.hex_b0.Thm_GlobalTheory_FrameBiextId_hF
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_0e.hex_ad.Thm_GlobalTheory_IsSmoothBlowupSeq_single
import Theorems.hex_c8.hex_eb.Thm_GlobalTheory_ProjBlowup_isLB_pullO
import Theorems.hex_6d.hex_be.Thm_GlobalTheory_PsiScalIn_key
import Theorems.hex_ea.hex_39.Thm_GlobalTheory_SS_Smoothening_Cov_single
import Theorems.hex_ac.hex_71.Thm_GlobalTheory_SW_TransComp_key
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_21.hex_62.Thm_GlobalTheory_VMetric_IsCInf_map
import Theorems.hex_f7.hex_7d.Thm_GlobalTheory_VeryAmplePow_key
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_cf.hex_29.Thm_P2M_GlobalTheory_exists_algEquiv_pi_henselianLocalRing__cbd881570b99
import Theorems.hex_92.hex_2d.Thm_P2M_GlobalTheory_exists_baseChange_injective_of_dense__4624a04d1828
import Theorems.hex_84.hex_07.Thm_P2M_GlobalTheory_exists_baseChange_surjective_of_dense__a932f7bbd364
import Theorems.hex_ee.hex_18.Thm_P2M_GlobalTheory_exists_etale_lift_of_etale__a24e3223580a
import Theorems.hex_25.hex_b4.Thm_P2M_GlobalTheory_exists_etale_lift_of_isSeparable__dcb8f7dde308
import Theorems.hex_b7.hex_f0.Thm_P2M_GlobalTheory_exists_free_tensor_of_isUnit__5f2cbf569555
import Theorems.hex_64.hex_cf.Thm_P2M_GlobalTheory_exists_pow_smul_mem_range_of_surjective_baseChange__8fa7102229f8
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
import Theorems.hex_53.hex_30.Thm_P2M_GlobalTheory_generic_freeness__a4725f454720
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_8b.hex_1d.Thm_P2M_GlobalTheory_pic_groupAlgebra_of_isIntegrallyClosed__4f9bdb8fe068
import Theorems.hex_0a.hex_3c.Thm_P2M_GroundTheory_Heights__Heights_ChartLatSection_form_mem_iff_6b464eb5ceeb
import Theorems.hex_9f.hex_4a.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_PFContracted_key_d10b44fcabab
import Theorems.hex_64.hex_7d.Thm_P2M_GroundTheory_Heights__Heights_OrbitChartMult_multAt_eq_localQuotLength_of_083cc3b8006e
import Theorems.hex_f5.hex_d3.Thm_P2M_GroundTheory_Heights__Heights_OrbitChartMult_weightedHomogeneousComponent_mem_of_isMultiHomogIdeal_91ec1ac4e335
import Theorems.hex_6d.hex_36.Thm_P2M_ReciprocityTheory_L2DbarEstimates_Y_grow__0127ce8a0150
import Theorems.hex_13.hex_02.Thm_P2M_UpperTheory_Reformulated_B_AdicCompleteRootExistence_exists_root_of_dvd__8130b8fccf10
import Theorems.hex_c6.hex_74.Thm_P2M_UpperTheory_Reformulated_B_CardEmbeddingsRestrict_card_embeddings_restrict__3e5c16d106ca
import Theorems.hex_33.hex_45.Thm_P2M_UpperTheory_Reformulated_B_CommonMajorizingLattice_majLattice_common__06b6d465f20d
import Theorems.hex_88.hex_6d.Thm_P2M_UpperTheory_Reformulated_B_DYla1_main__4c524b73bdcb
import Theorems.hex_e2.hex_e7.Thm_P2M_UpperTheory_Reformulated_B_ExistsValuationSubLeOne_exists_valuation_sub_le_one__2c694883c8a0
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
import Theorems.hex_e7.hex_d0.Thm_P2M_UpperTheory_Reformulated_B_Qe3b_measurePreserving_swapPi__572dad87e320
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_74.hex_a5.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux11__5b656cfe231c
import Theorems.hex_41.hex_2a.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux12__47cd1097fb73
import Theorems.hex_77.hex_58.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux1__46bcffb5dcdc
import Theorems.hex_d7.hex_9d.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux2__390a7bbeff16
import Theorems.hex_ef.hex_74.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux3__73b85d5b6fef
import Theorems.hex_5a.hex_a6.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_laurent_T_neg_one_mul_T_one__cb89f582ff5e
import Theorems.hex_15.hex_e6.Thm_ReciprocityTheory_AnForm_R_WData_mult
import Theorems.hex_45.hex_be.Thm_ReciprocityTheory_ChartRestriction_G_FD_BlockIdentityExpansion_key
import Theorems.hex_80.hex_bb.Thm_ReciprocityTheory_ChartRestriction_G_I2_DimC_key


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry Limits TopologicalSpace MvPolynomial
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.AbLaw GlobalTheory.CechPic GlobalTheory.ProjSpace GlobalTheory.CxPts GlobalTheory.Cartier GlobalTheory.ArInt
open GroundTheory.Arith.SchemeCoh GroundTheory.Arith.SchemeCoh.ProjSpace
open ReciprocityTheory.ChartRestriction.G.Geo (MRing IsMultiHomog IsRelevant IsMultiProjPrime divSupp multAt geoNum charOf)
open GlobalTheory.CompanionTheory.MPDict GlobalTheory.CompanionTheory.MixZ GlobalTheory GlobalTheory.ProjBlowup
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.MixZ GlobalTheory.CompanionTheory.MixZ.DivCyc
variable {m : ℕ} {n : Fin (m + 1) → ℕ}
open GroundTheory.Heights₂.Heights (coordDeg localQuotLength)
namespace GlobalTheory.CompanionTheory.MixZ.DivCyc
theorem _root_.solution (m : ℕ) (n : Fin (m + 1) → ℕ) (Z : Scheme.{0}) [IsIntegral Z] [IsLocallyNoetherian Z] (f : Z ⟶ MP ℤ m n) [IsClosedImmersion f]
    (k : Fin (m + 1)) (l : Bk n k) (hs : genericPoint Z ∈ Out.nonzeroLocus (pullFormSec (f ≫ prB n k) (X l) (isHomogeneous_X ℤ l))) (w : Z) (hw : Order.coheight w = 1) :
    (divOfSec (isLB_pullO (f ≫ prB n k) 1) (pullFormSec (f ≫ prB n k) (X l) (isHomogeneous_X ℤ l)) hs).mult w = (multAt (ptIdeal (f (genericPoint Z)) ⊔ Ideal.span {(X ⟨k, l⟩ : Pol n)}) (ptIdeal (f w)) : ℤ) := by
  classical
  let c : ∀ k, Bk n k := ptChart (f w)
  have hwc : w ∈ f ⁻¹ᵁ mchart c := GlobalTheory.CompanionTheory.MPDict.Spec.mem_mchart_ptChart (f w)
  have hg : genericPoint Z ∈ f ⁻¹ᵁ mchart c := (genericPoint_specializes w).mem_open (f ⁻¹ᵁ mchart c).isOpen hwc
  have hi : w ∈ (pullO (f ≫ prB n k) 1).U (c k) := mchart_le c k hwc
  haveI : Nonempty (f ⁻¹ᵁ mchart c) := ⟨⟨w, hwc⟩⟩
  rw [mult_divOfSec hw hi, germ_sec f c w hwc k l hi, length_stalk f c w hwc]
  have hP : (ptIdeal (f w)).map (eps f c) = ptPrime f c w hwc := map_eps_ptIdeal f c w hwc
  haveI : ((ptIdeal (f w)).map (eps f c)).IsPrime := hP ▸ inferInstance
  haveI hVp : (ptIdeal (f w)).IsPrime := (isMultiProjPrime_ptIdeal m n (f w)).1
  have hVh : Geo.IsMultiHomogIdeal (ptIdeal (f w)) := (isMultiProjPrime_ptIdeal m n (f w)).2.1
  have hXV : ∀ k, (X ⟨k, c k⟩ : Pol n) ∉ ptIdeal (f w) := fun k h =>
    (GlobalTheory.CompanionTheory.MPDict.Spec.ptCoord_ne_zero_iff (f w) k (c k)).2 (mem_ptChart (f w) k)
      ((GlobalTheory.CompanionTheory.MPDict.Spec.X_mem_ptIdeal_iff (f w) _).1 h)
  have key := GroundTheory.Heights₂.Heights.OrbitChartMult.multAt_eq_localQuotLength_of (n := n) (eps f c) (gam f c)
    (fun hF => gam_of_form f c hF) (ptIdeal (f w)) (eps_surjective f c) (ptIdeal (f (genericPoint Z)))
    (gam_eq_zero_iff f c hg)
    (fun v hv e => GroundTheory.Heights₂.Heights.OrbitChartMult.weightedHomogeneousComponent_mem_of_isMultiHomogIdeal hVh hv e)
    (fun hF h => (form_mem_iff f c w hwc hF).2 (hP ▸ h)) c (eps_X_chart f c) hXV
    (s := X ⟨k, l⟩) (a := Pi.single k 1) (isWeightedHomogeneous_X ℤ _ _)
  rw [key, localQuot_congr hP]
end GlobalTheory.CompanionTheory.MixZ.DivCyc
