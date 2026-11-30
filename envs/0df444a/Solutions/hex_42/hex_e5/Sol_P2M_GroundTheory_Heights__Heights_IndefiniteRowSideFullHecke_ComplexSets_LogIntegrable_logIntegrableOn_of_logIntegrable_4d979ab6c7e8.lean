-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_ComplexSets_LogIntegrable_logIntegrableOn_of_logIntegrable_4d979ab6c7e8
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T04:42:03.051083+00:00
-- url     : https://prove2.me/submissions/65ece4ca-6153-48c5-989d-5c1af1c7cd68

import Mathlib
import Definitions.hex_e7.hex_12.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StatementsCurrent
import Definitions.hex_3f.hex_4f.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_EqZeroOfMemZeroLocusLineOriginIdeal
import Definitions.hex_bd.hex_a2.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_ImportsBis
import Definitions.hex_92.hex_d4.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_GraphChartEventuallyEqSheet
import Definitions.hex_13.hex_28.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StatementsSheetMeasurable
import Definitions.hex_70.hex_64.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_LogIntegrableOnOfLogIntegrable
import Theorems.hex_bb.hex_77.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_ComplexSets_chartAbsDens_indicator_le_4689caedb961
import Theorems.hex_61.hex_a7.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_ComplexSets_isFiniteProj_iff_2c15bda3c982
import Theorems.hex_a5.hex_2b.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_ComplexSets_projIntegrable_iff_fd71fe26c6a1


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.ComplexSets
open MvPolynomial MeasureTheory Filter
noncomputable section
variable {n d : ℕ}
namespace GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.ComplexSets
namespace LogIntegrable
theorem _root_.solution (hM : GroundTheory.Heights₂.Heights.SheetSumMeasurable.Statement)
    (h : GroundTheory.Heights₂.Heights.LogIntegrable.Statement) : LogIntegrableOn.Statement := by
  intro n d J A φ u B hJ hA hφ hu hB hBb
  have hA' := (isFiniteProj_iff hJ).mp hA
  obtain ⟨R, hR⟩ := hBb.subset_closedBall 0
  have hI := h n d J A u φ R hJ.isPrime hJ.dim hA' hu hφ
  have hcont : Continuous fun x : Fin n → ℂ => GroundTheory.Heights₂.Heights.linEval u x := by
    unfold GroundTheory.Heights₂.Heights.linEval
    fun_prop
  have hmeas : Measurable (B.indicator fun x => Real.log ‖GroundTheory.Heights₂.Heights.linEval u x‖) :=
    (Real.measurable_log.comp (continuous_norm.comp hcont).measurable).indicator hB
  rw [projIntegrable_iff]
  refine hI.mono' (hM n d J A _ φ hJ.isPrime hJ.dim hA' hmeas hφ).2.aestronglyMeasurable
    (Eventually.of_forall fun y => ?_)
  obtain ⟨h0, h1⟩ := chartAbsDens_indicator_le hA' φ
    (fun x => Real.log ‖GroundTheory.Heights₂.Heights.linEval u x‖) hR y
  rw [Real.norm_eq_abs]
  exact (abs_of_nonneg h0).le.trans h1
end LogIntegrable
end GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.ComplexSets
