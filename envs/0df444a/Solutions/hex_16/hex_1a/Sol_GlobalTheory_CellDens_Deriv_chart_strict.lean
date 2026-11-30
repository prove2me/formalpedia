-- Prove2me | solution 1 for GlobalTheory.CellDens.Deriv.chart_strict
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T23:51:34.708289+00:00
-- url     : https://prove2.me/submissions/cb70b636-a9f6-4c09-a7e0-d155a83d4a08

import Mathlib
import Definitions.hex_13.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_Dchart
import Definitions.hex_0a.hex_62.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BigCellExponentialChartStrictDifferentiableSumma
import Theorems.hex_98.hex_f8.Thm_GlobalTheory_CellDens_Deriv_chart_deriv
import Theorems.hex_f1.hex_56.Thm_GlobalTheory_CellDens_Deriv_chart_contOn
import Theorems.hex_68.hex_42.Thm_GlobalTheory_CellDens_Deriv_chart_zero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Filter Topology Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf GlobalTheory.Amp GlobalTheory.CellDens
open scoped InnerProductSpace ENNReal
open GlobalTheory GlobalTheory.CellDens GlobalTheory.CellDens.Deriv
namespace GlobalTheory.CellDens.Deriv
theorem _root_.solution : ∀ (k r : ℕ), chart k r 0 = 1 ∧ ContinuousOn (chart k r) (Metric.ball 0 1) ∧
    ∀ i j, ∃ D : EE k r →L[ℝ] ℂ, HasStrictFDerivAt (fun v => chart k r v i j) D 0 ∧
      ∀ v, D v = dchart k r v i j :=
  fun k r => ⟨chart_zero k r, chart_contOn k r, chart_deriv k r⟩
end GlobalTheory.CellDens.Deriv
