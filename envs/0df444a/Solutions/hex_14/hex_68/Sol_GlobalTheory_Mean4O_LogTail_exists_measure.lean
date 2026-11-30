-- Prove2me | solution 1 for GlobalTheory.Mean4O.LogTail.exists_measure
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T03:34:39.602167+00:00
-- url     : https://prove2.me/submissions/14c7dc54-048f-4c3f-af45-7f60af5014c1

import Mathlib
import Definitions.hex_7f.hex_22.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FirstChernLeviEqConstant
import Definitions.hex_6b.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MixedIntegralCutoffLogDecayStatement
import Definitions.hex_cf.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TailLogIntegralBoundOfDistributionStatement
import Definitions.hex_4d.hex_c2.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_DegreeIntA
import Definitions.hex_5b.hex_07.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_MaMeasureB
import Definitions.hex_43.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ContDiffAtOfIsPotential
import Definitions.hex_ca.hex_75.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MixedIntegralTailBoundExists
import Theorems.hex_3b.hex_47.Thm_GlobalTheory_Mean4O_LogTail_dens_cont
import Theorems.hex_d6.hex_64.Thm_GlobalTheory_Mean4O_LogTail_dens_chart
import Theorems.hex_e2.hex_9f.Thm_GlobalTheory_Mean4O_LogTail_dens_nonneg
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_eb.hex_d9.Thm_Formalism_MainNotions_FamP_Large_mono
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_a3.hex_15.Thm_ReciprocityTheory_AnForm_M_chi_comp_continuousOn
import Theorems.hex_3e.hex_ab.Thm_ReciprocityTheory_AnForm_M_dI_target_of_weights
import Theorems.hex_0d.hex_02.Thm_ReciprocityTheory_AnForm_M_existsPartition
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_8b.hex_94.Thm_ReciprocityTheory_AnForm_M_integrableOn_weight
import Theorems.hex_7c.hex_af.Thm_ReciprocityTheory_AnForm_M_mInt_eq_integralWith
import Theorems.hex_00.hex_32.Thm_ReciprocityTheory_AnForm_M_map_withDensity_integrable_integral
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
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
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply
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
open MvPolynomial Formalism.DegreeFormula Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions Formalism.MainNotions.WeightThresholdDefs Filter Topology Classical
open ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GlobalTheory.FlagPoly GlobalTheory.FlagAr GlobalTheory.Mean4 GlobalTheory.Mean4O
open MeasureTheory
noncomputable section
open GlobalTheory GlobalTheory.Mean4O GlobalTheory.Mean4O.LogTail
variable {e : ℕ} {X : Type} [TopologicalSpace X]
namespace GlobalTheory.Mean4O.LogTail
theorem _root_.solution [CompactSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
    {A : FinHolAtlas e X} {Z : Set X} (hZ : IsClosed Z) {Φ : Fin e → LocPot X}
    (hΦ : ∀ i, PotOff A Z (Φ i)) (hp : ∀ i, PshOff A Z (Φ i)) :
    ∃ μ : Measure X, ∀ g : X → ℝ, Measurable g → (∀ x ∈ Z, g x = 0) →
      (MIntegrable A Φ g ↔ Integrable g μ) ∧ (Integrable g μ → mInt A Φ g = ∫ x, g x ∂μ) := by
  have hne : Nonempty (ChartPartition A) := existsPartition A
  set P := hne.some with hP
  have hO : ∀ j, IsOpen ((A.chart j).target ∩ (A.chart j).symm ⁻¹' Zᶜ) := fun j =>
    (A.chart j).isOpen_inter_preimage_symm hZ.isOpen_compl
  refine ⟨∑ j, ((volume.restrict ((A.chart j).target ∩ (A.chart j).symm ⁻¹' Zᶜ)).withDensity fun y =>
    ENNReal.ofReal (P.χ j ((A.chart j).symm y) * locDens A Φ j y)).map (A.chart j).symm, fun g hg hg0 => ?_⟩
  have key := fun j => map_withDensity_integrable_integral
    (w := fun y => P.χ j ((A.chart j).symm y) * locDens A Φ j y) (hO j)
    ((A.chart j).continuousOn_symm.mono Set.inter_subset_left)
    (((chi_comp_continuousOn P j).mono Set.inter_subset_left).mul (dens_cont hZ hΦ j))
    (fun y hy => mul_nonneg (P.nonneg j _) (dens_nonneg hZ hΦ hp j hy.1 hy.2)) hg
  have hz : ∀ j, ∀ y ∈ (A.chart j).target \ ((A.chart j).target ∩ (A.chart j).symm ⁻¹' Zᶜ),
      g ((A.chart j).symm y) = 0 := fun j y hy => hg0 _ (by
    by_contra h
    exact hy.2 ⟨hy.1, h⟩)
  rw [integrable_finsetSum_measure]
  refine ⟨⟨fun h j _ => (key j).1.2 ?_, fun h => ?_⟩, fun h => ?_⟩
  · refine ((integrableOn_weight A P Φ g h j).mono_set Set.inter_subset_left).congr_fun
      (fun y _ => ?_) (hO j).measurableSet
    ring
  · have hD : DIChartDens A (fun j y => if (A.chart j).symm y ∈ Z then 0 else locDens A Φ j y) := by
      intro a b z hz hz2
      simp only [(A.chart b).left_inv hz2]
      split_ifs with h'
      · simp
      · exact dens_chart hZ hΦ a b z hz hz2 h'
    have h2 := dI_target_of_weights A P hD g (fun j => ?_)
    · intro j K hK hKc
      refine ((h2 j).mono_set hK).congr_fun (fun y _ => ?_) hKc.measurableSet
      by_cases h' : (A.chart j).symm y ∈ Z
      · simp [hg0 _ h']
      · simp [h']
    · refine IntegrableOn.of_forall_sdiff_eq_zero (s := (A.chart j).target ∩ (A.chart j).symm ⁻¹' Zᶜ) ?_
        (A.chart j).open_target.measurableSet (fun y hy => by simp [hz j y hy])
      refine ((key j).1.1 (h j (Finset.mem_univ j))).congr_fun (fun y hy => ?_) (hO j).measurableSet
      have h' : (A.chart j).symm y ∉ Z := hy.2
      simp only [h', if_false]
      ring
  · rw [integral_finsetSum_measure h, mInt_eq_integralWith A Φ hne]
    unfold integralWith
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [(key j).2, setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (A.chart j).open_target.measurableSet
      (Set.inter_subset_left (t := (A.chart j).symm ⁻¹' Zᶜ)) (fun y hy => by simp [hz j y hy])]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    simp only
    ring
end GlobalTheory.Mean4O.LogTail
