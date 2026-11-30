-- Prove2me | solution 1 for GlobalTheory.T.unitaryTubeProductChart_hasStrictFDerivAt_entry
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T07:54:30.528991+00:00
-- url     : https://prove2.me/submissions/8f15f584-9572-4e56-9ecb-d420f6cb28d7

import Mathlib
import Definitions.hex_f3.hex_20.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnitaryTubeProductChartHasStrictFDerivAtEntry
import Definitions.hex_20.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BlkExt
import Definitions.hex_38.hex_75.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnitaryTubeProductChartHasStrictFDerivAtEntryStatement
import Theorems.hex_38.hex_af.Thm_GlobalTheory_TubeDeriv_chart_hasStrictFDerivAt


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Filter Topology Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf GlobalTheory.Amp GlobalTheory.Tube
open scoped InnerProductSpace ENNReal ComplexConjugate
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (k : ℕ) (η : ℝ) (i j : Fin (k + 1)), ∃ D : Par k →L[ℝ] ℂ, HasStrictFDerivAt (fun x : Par k => chart η x i j) D 0 ∧ ∀ v, D v = tang η v i j := by
  first | exact @GlobalTheory.TubeDeriv.chart_hasStrictFDerivAt | exact GlobalTheory.TubeDeriv.chart_hasStrictFDerivAt | (intros; apply GlobalTheory.TubeDeriv.chart_hasStrictFDerivAt <;> assumption)
end _root_.GlobalTheory.T
