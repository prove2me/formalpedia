-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_ChartSheetNoRatNull_proof_6eda748823bf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T17:40:31.197137+00:00
-- url     : https://prove2.me/submissions/7d3de96f-437d-4b6d-a86f-8a6701a29ab4

import Mathlib
import Definitions.hex_70.hex_79.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StChartSheetNoRatNull
import Definitions.hex_33.hex_d0.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_PCriticalFibreInfinite
import Definitions.hex_14.hex_17.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PSheetOnlyNull
import Definitions.hex_fb.hex_64.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PDiscriminantSheetCover
import Definitions.hex_f2.hex_08.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PBadSetSmaller
import Definitions.hex_1e.hex_55.Def_ReciprocityTheory_AnalyticForms_AnalyticCharts_NullZero
import Definitions.hex_be.hex_61.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_PChartSheetNoRatNull
import Theorems.hex_52.hex_c9.Thm_P2M_GroundTheory_Heights__Heights_ChartSheetNoRatNull_volume_image_zero_be282d965b10
import Theorems.hex_c6.hex_a6.Thm_P2M_GroundTheory_Heights__Heights_ChartSheetNoRatNull_isOpen_dom_3785c1c9bd0c
import Theorems.hex_54.hex_6d.Thm_P2M_GroundTheory_Heights__Heights_ChartSheetNoRatNull_differentiableOn_ratMap_comp_fa0942df9e17
import Theorems.hex_75.hex_eb.Thm_P2M_GroundTheory_Heights__Heights_ChartSheetNoRatNull_exists_det_ne_zero_5fab6d11b45a
import Theorems.hex_17.hex_76.Thm_P2M_GroundTheory_Heights__Heights_ChartSheetNoRatNull_exists_ratSheet_of_det_ne_zero_dce3d524ba34
import Theorems.hex_ee.hex_df.Thm_P2M_GroundTheory_Heights__Heights_SheetAreaCompare_exists_sheet_nhds_3a65cabffced
import Theorems.hex_23.hex_31.Thm_P2M_GroundTheory_Heights__Heights_SheetOnlyNull_analyticOnNhd_det_jacC_ddf5e32b96d3
import Theorems.hex_9d.hex_3f.Thm_P2M_GroundTheory_Heights__Heights_SheetOnlyNull_exists_det_ne_zero_9afc28185559
import Theorems.hex_54.hex_eb.Thm_P2M_GroundTheory_Heights__Heights_SheetOnlyNull_exists_sheet_nhds_e46767207946
import Theorems.hex_25.hex_89.Thm_P2M_GroundTheory_Heights__Heights_SheetSumMeasurable_exists_sheet_nhds_e78e98ed3372
import Theorems.hex_2a.hex_93.Thm_ReciprocityTheory_AnForm_volume_eq_zero_of_locally_in_analytic_zero_set


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open MvPolynomial MeasureTheory Filter Topology Matrix ComplexSets
noncomputable section
open ChartSheetNoRatNull
namespace GroundTheory.Heights₂.Heights
namespace ChartSheetNoRatNull
theorem _root_.solution : ChartSheetNoRatNull.Statement := by
  intro n d J A p q hJ _ hA hq hfin
  set B := {x | x ∈ zeroSet J ∧ (∃ s, IsSheetAt J A x s) ∧ eval x q ≠ 0 ∧
    ¬ ∃ s', RatChart.IsRatSheetAt J p q x s'} with hBdef
  choose σ Us W hUs hW hσd hWsh hxW using
    fun x : Fin n → ℂ => SheetOnlyNull.exists_sheet_nhds (J := J) (A := A) x
  obtain ⟨T, hTc, hTU⟩ := TopologicalSpace.isOpen_iUnion_countable W hW
  have hpiece : ∀ i, volume ((fun x => A *ᵥ x) '' (B ∩ W i)) = 0 := by
    intro i
    apply ReciprocityTheory.AnForm.volume_eq_zero_of_locally_in_analytic_zero_set
    rintro _ ⟨x, ⟨hxB, hxWi⟩, rfl⟩
    obtain ⟨-, hsh⟩ := hWsh i x ⟨hxB.1, hxWi⟩
    obtain ⟨U', hU', hyU', hsd', hsx, hsec', -⟩ := hsh
    have hD' := isOpen_dom q hU' hsd'
    have hAxD : A *ᵥ x ∈ U' ∩ σ i ⁻¹' {x | eval x q ≠ 0} :=
      ⟨hyU', by simp only [Set.mem_preimage, hsx]; exact hxB.2.2.1⟩
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hD' _ hAxD
    refine ⟨Metric.ball (A *ᵥ x) r, Metric.isOpen_ball, Metric.mem_ball_self hr,
      (convex_ball _ r).isPreconnected,
      fun w => (ReciprocityTheory.AnForm.A.jacC (fun v => RatChart.ratMap p q (σ i v)) w).det,
      (SheetOnlyNull.analyticOnNhd_det_jacC hD' (differentiableOn_ratMap_comp p q hsd')).mono hball,
      exists_det_ne_zero hfin hsd' hsec' Metric.isOpen_ball hball ⟨_, Metric.mem_ball_self hr⟩, ?_⟩
    rintro _ ⟨⟨x'', ⟨hx''B, hx''W⟩, rfl⟩, -⟩
    by_contra hne
    exact hx''B.2.2.2
      (exists_ratSheet_of_det_ne_zero (hWsh i x'' ⟨hx''B.1, hx''W⟩).2 hx''B.2.2.1 hne)
  have hBnull : volume ((fun x => A *ᵥ x) '' B) = 0 := by
    refine measure_mono_null ?_ ((measure_biUnion_null_iff hTc).2 fun i _ => hpiece i)
    rintro _ ⟨x, hxB, rfl⟩
    have hx : x ∈ ⋃ i ∈ T, W i := hTU ▸ Set.mem_iUnion.2 ⟨x, hxW x hxB.2.1⟩
    obtain ⟨i, hiT, hxi⟩ := Set.mem_iUnion₂.1 hx
    exact Set.mem_biUnion hiT ⟨x, ⟨hxB, hxi⟩, rfl⟩
  refine measure_mono_null ?_ (measure_union_null hBnull (volume_image_zero hJ hA hq))
  rintro _ ⟨x, ⟨hxZ, hxs, hnot⟩, rfl⟩
  by_cases hqx : eval x q = 0
  · exact Or.inr ⟨x, ⟨hxZ, hqx⟩, rfl⟩
  · exact Or.inl ⟨x, ⟨hxZ, hxs, hqx, hnot⟩, rfl⟩
end ChartSheetNoRatNull
end GroundTheory.Heights₂.Heights
