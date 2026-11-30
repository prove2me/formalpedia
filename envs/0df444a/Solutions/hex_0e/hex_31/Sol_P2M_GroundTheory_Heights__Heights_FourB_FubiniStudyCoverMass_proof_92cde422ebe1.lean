-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_FourB_FubiniStudyCoverMass_proof_92cde422ebe1
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T11:19:42.97786+00:00
-- url     : https://prove2.me/submissions/bf1b7bc3-4e21-46f8-b861-bd8089f72bd1

import Mathlib
import Definitions.hex_d7.hex_4f.Def_GroundTheory_HeightsAndTheta_Heights_LocalDensities_Statements
import Definitions.hex_df.hex_ff.Def_GroundTheory_HeightsAndTheta_Heights_LocalDensities_StatementsFSDensity
import Definitions.hex_57.hex_98.Def_GroundTheory_HeightsAndTheta_Heights_LocalDensities_StatementsChartPartition
import Definitions.hex_18.hex_4b.Def_GroundTheory_HeightsAndTheta_Heights_LocalDensities_StatementsCoverInt
import Definitions.hex_63.hex_9d.Def_GroundTheory_HeightsAndTheta_Heights_FubiniStudy
import Definitions.hex_86.hex_5c.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_AnalyticSubsetChartLocal
import Definitions.hex_30.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PshShiftA
import Definitions.hex_41.hex_1b.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_Pullback
import Definitions.hex_61.hex_82.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_LocDens
import Definitions.hex_8a.hex_bd.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_LintegralImageEqLintegralNormSqDetMul
import Definitions.hex_0e.hex_66.Def_GroundTheory_HeightsAndTheta_Heights_LocalDensities_PFubiniStudyCoverMass
import Theorems.hex_db.hex_c6.Thm_P2M_GroundTheory_Heights__Heights_FourB_fubiniStudyCover_levi_nonneg_3c5790529bb6
import Theorems.hex_ae.hex_b0.Thm_P2M_GroundTheory_Heights__Heights_FourB_coverFS_locDens_8c8272be5b23
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_9e.hex_8b.Thm_P2M_GroundTheory_Heights__Heights_CP_fsVolumeDensity_eq_c18037e5db90
import Theorems.hex_7b.hex_91.Thm_P2M_GroundTheory_Heights__Heights_CP_measurable_fsVolumeDensity_3dd24d3b5616
import Theorems.hex_70.hex_42.Thm_ReciprocityTheory_AnForm_M_analyticNull
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_7f.hex_62.Thm_ReciprocityTheory_AnForm_M_potSmoothOn
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
import Theorems.hex_90.hex_38.Thm_ReciprocityTheory_AnForm_continuousOn_levi
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.FourB
open ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M MeasureTheory Filter Topology
open scoped ContDiff
noncomputable section
namespace GroundTheory.Heights₂.Heights.FourB
namespace FubiniStudyCoverMass
theorem _root_.solution (hFS : FubiniStudyChartDensity.Statement)
    (hPart : ChartPartitionExists.Statement) (hCov : CoverChartLIntegral.Statement) :
    FubiniStudyCoverMass.Statement := by
  intro e X _ _ _ _ A P q M₀ Δ d hH
  have hH' := hH
  obtain ⟨hP, hM, hAn, hInt, hq, hΔc, hΔ0, hcov, hdeg, -⟩ := hH'
  refine ⟨?_, ?_⟩
  ·
    intro x j y hy w
    by_contra hneg
    have hneg' := not_le.1 hneg
    have hU : IsOpen ((A.chart j).target ∩ (A.chart j).symm ⁻¹' P.U x) :=
      (A.chart j).isOpen_inter_preimage_symm (P.isOpen_U x)
    have hc : ContinuousAt (fun y' => levi (P.φ x ∘ (A.chart j).symm) y' w) y := by
      have h := (continuousOn_levi hU (potSmoothOn A P hP x j)).continuousAt
        ((hU.prod isOpen_univ).mem_nhds (Set.mk_mem_prod hy (Set.mem_univ w)))
      have hpair : ContinuousAt (fun y' : Fin e → ℂ => (y', w)) y :=
        continuousAt_id.prodMk continuousAt_const
      exact ContinuousAt.comp (f := fun y' : Fin e → ℂ => (y', w)) h hpair
    have hev : ∀ᶠ y' in 𝓝 y, levi (P.φ x ∘ (A.chart j).symm) y' w < 0 ∧
        y' ∈ (A.chart j).target ∩ (A.chart j).symm ⁻¹' P.U x :=
      (hc.eventually (gt_mem_nhds hneg')).and (hU.mem_nhds hy)
    have hfr : ∃ᶠ y' in 𝓝 y, (A.chart j).symm y' ∈ M₀ := by
      intro hno
      obtain ⟨N, hNsub, hNo, hyN⟩ := mem_nhds_iff.1 (hno.and ((A.chart j).open_target.mem_nhds hy.1))
      have himg : IsOpen ((A.chart j).symm '' N) :=
        (A.chart j).isOpen_image_symm_of_subset_target hNo fun z hz => (hNsub hz).2
      have hsub : (A.chart j).symm '' N ⊆ interior M₀ᶜ :=
        interior_maximal (by rintro _ ⟨z, hz, rfl⟩; exact (hNsub hz).1) himg
      rw [hInt] at hsub
      exact hsub ⟨y, hyN, rfl⟩
    obtain ⟨y', hm, hlt, hyU⟩ := (hfr.and_eventually hev).exists
    exact absurd (fubiniStudyCover_levi_nonneg hFS hH x j hyU.1 hyU.2 hm w) (not_le.2 hlt)
  ·
    have hχ : Nonempty (ChartPartition A) := hPart A
    set χ := hχ.some with hχdef
    have hmass : maMeasure A (fun _ => P) Set.univ = ∑ j, ∫⁻ y in (A.chart j).target,
        ENNReal.ofReal (χ.χ j ((A.chart j).symm y) * locDens A (fun _ => P) j y) := by
      rw [maMeasure, dif_pos hχ, Measure.coe_finsetSum, Finset.sum_apply]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Measure.map_apply_of_aemeasurable ?_ MeasurableSet.univ, Set.preimage_univ,
        withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
      exact ((A.chart j).continuousOn_symm.aemeasurable
        (A.chart j).open_target.measurableSet).mono_ac (withDensity_absolutelyContinuous _ _)
    have hpiece : ∀ j, ∫⁻ y in (A.chart j).target,
        ENNReal.ofReal (χ.χ j ((A.chart j).symm y) * locDens A (fun _ => P) j y) =
        ∫⁻ y in (A.chart j).target ∩ (A.chart j).symm ⁻¹' M₀,
          ENNReal.ofReal (χ.χ j ((A.chart j).symm y)) *
            ENNReal.ofReal (‖LinearMap.det (fderiv ℂ (q ∘ (A.chart j).symm) y :
              (Fin e → ℂ) →ₗ[ℂ] (Fin e → ℂ))‖ ^ 2) *
            (fun z => ENNReal.ofReal (CP.fsVolumeDensity (N := e) 0 z)) (q ((A.chart j).symm y)) := by
      intro j
      have hae : ((A.chart j).target : Set (Fin e → ℂ)) =ᵐ[volume]
          ((A.chart j).target ∩ (A.chart j).symm ⁻¹' M₀ : Set (Fin e → ℂ)) := by
        refine ae_eq_set.2 ⟨measure_mono_null ?_ (analyticNull A M₀ᶜ hAn hInt j), ?_⟩
        · rintro y ⟨hy, hyV⟩
          exact ⟨(A.chart j).symm y, ⟨fun hm => hyV ⟨hy, hm⟩, (A.chart j).map_target hy⟩,
            (A.chart j).right_inv hy⟩
        · rw [Set.sdiff_eq_empty.2 Set.inter_subset_left, measure_empty]
      rw [setLIntegral_congr hae]
      refine setLIntegral_congr_fun ((A.chart j).isOpen_inter_preimage_symm hM).measurableSet
        fun y hy => ?_
      rw [coverFS_locDens hFS hH j hy.1 hy.2]
      beta_reduce
      rw [CP.fsVolumeDensity_eq,
        ENNReal.ofReal_mul (χ.nonneg j _), ENNReal.ofReal_mul (by positivity)]
      simp only [normSqSum]
      ring
    have hmeas : Measurable fun z => ENNReal.ofReal (CP.fsVolumeDensity (N := e) 0 z) :=
      (CP.measurable_fsVolumeDensity 0).ennreal_ofReal
    rw [hmass, Finset.sum_congr rfl fun j _ => hpiece j,
      hCov A χ q M₀ Δ d ⟨hM, hq, hΔc, hcov, hdeg⟩ _ hmeas,
      setLIntegral_congr (ae_eq_univ.2 (by rwa [compl_compl])), Measure.restrict_univ,
      CP.lintegral_fsVolumeDensity, mul_one]
end FubiniStudyCoverMass
end GroundTheory.Heights₂.Heights.FourB
