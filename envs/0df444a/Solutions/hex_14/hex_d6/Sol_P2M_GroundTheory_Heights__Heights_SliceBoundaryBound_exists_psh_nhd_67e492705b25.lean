-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_SliceBoundaryBound_exists_psh_nhd_67e492705b25
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T11:58:38.10994+00:00
-- url     : https://prove2.me/submissions/87223a7e-d0ae-488a-82d7-f9c426f69856

import Mathlib
import Definitions.hex_f6.hex_6f.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StSliceBoundaryBound
import Definitions.hex_76.hex_58.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StSliceFormMass
import Definitions.hex_19.hex_2a.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PCutOffBoundaryBound
import Definitions.hex_d9.hex_21.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PMaDensLeibniz
import Definitions.hex_75.hex_01.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PSliceIdeal
import Definitions.hex_71.hex_aa.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PSliceSectionMass
import Definitions.hex_d8.hex_af.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PFormIntSymm
import Definitions.hex_9d.hex_1a.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PConeChartGram
import Definitions.hex_24.hex_76.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PSheetLogNormDens
import Definitions.hex_67.hex_48.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_PartsAlg
import Definitions.hex_06.hex_a1.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PSliceBoundaryBound
import Theorems.hex_69.hex_67.Thm_P2M_GroundTheory_Heights__Heights_SliceBoundaryBound_levi_log_dualNorm_comp_nonneg_b52dfd68c79e
import Theorems.hex_e3.hex_85.Thm_P2M_GroundTheory_Heights__Heights_HermNorm_contDiffOn_log_dualNorm_e8475040d0f2
import Theorems.hex_63.hex_a5.Thm_P2M_GroundTheory_Heights__Heights_contDiffOn_log_dualNorm_a92d55d266bf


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
open MvPolynomial MeasureTheory Filter Topology Matrix ComplexSets ReciprocityTheory.AnForm ReciprocityTheory.AnForm.A
open GroundTheory.Heights₂.Heights.LowerBoundFree.FubiniLevi CutOffBoundaryBound
open scoped ContDiff
noncomputable section
open GroundTheory.Heights₂.Heights.SliceBoundaryBound
namespace GroundTheory.Heights₂.Heights.SliceBoundaryBound
theorem _root_.solution {n D : ℕ} (h : HermNorm n) {s : (Fin D → ℂ) → Fin n → ℂ} {y : Fin D → ℂ}
    (hs : AnalyticAt ℂ s y) (hy : s y ≠ 0) :
    ∃ U : Set (Fin D → ℂ), IsOpen U ∧ y ∈ U ∧
      ContDiffOn ℝ 2 ((fun x => Real.log (h.dualNorm x)) ∘ s) U ∧
      ∀ z ∈ U, ∀ ξ, 0 ≤ levi ((fun x => Real.log (h.dualNorm x)) ∘ s) z ξ := by
  have hev : ∀ᶠ z in 𝓝 y, AnalyticAt ℂ s z ∧ s z ≠ 0 :=
    hs.eventually_analyticAt.and (hs.continuousAt.eventually_ne hy)
  obtain ⟨U, hU, hUo, hyU⟩ := eventually_nhds_iff.mp hev
  refine ⟨U, hUo, hyU, fun z hz => ?_, fun z hz ξ =>
    levi_log_dualNorm_comp_nonneg h (hU z hz).1 (hU z hz).2 ξ⟩
  have hc : ContDiffAt ℝ 2 (fun x => Real.log (h.dualNorm x)) (s z) :=
    ((contDiffOn_log_dualNorm h).contDiffAt (isOpen_compl_singleton.mem_nhds (hU z hz).2)).of_le
      (WithTop.coe_le_coe.mpr le_top)
  exact (hc.comp z (hU z hz).1.restrictScalars.contDiffAt).contDiffWithinAt
end GroundTheory.Heights₂.Heights.SliceBoundaryBound
