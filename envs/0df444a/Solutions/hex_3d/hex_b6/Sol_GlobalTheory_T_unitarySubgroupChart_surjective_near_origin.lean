-- Prove2me | solution 1 for GlobalTheory.T.unitarySubgroupChart_surjective_near_origin
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T05:14:42.609213+00:00
-- url     : https://prove2.me/submissions/42d7976f-a2d3-4df8-90cb-a8eea2f9d5d2

import Mathlib
import Definitions.hex_81.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnitarySubgroupChartSurjectiveNearOrigin
import Definitions.hex_ac.hex_e1.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_SameKindIsometric
import Definitions.hex_13.hex_24.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_InvSubOneMem
import Definitions.hex_f7.hex_92.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnitarySubgroupChartSurjectiveNearOriginStatement
import Theorems.hex_42.hex_a8.Thm_GlobalTheory_GaugeSubChartSurj_chart_surj


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (n : ℕ) (ε : Fin n → Bool) (A : Submodule ℝ (Matrix (Fin n) (Fin n) ℂ)) (d : ℕ) (E : Fin d → Matrix (Fin n) (Fin n) ℂ), (∀ X ∈ A, ∀ Y ∈ A, X * Y ∈ A) → (∀ i k, ((E i * (E k)ᴴ).trace).re = if i = k then 1 else 0) → (∀ X, (X ∈ A ∧ Formalism.REAL.inG ε X) ↔ X ∈ Submodule.span ℝ (Set.range E)) → ∀ δ : ℝ, 0 < δ → ∃ ρ : ℝ, 0 < ρ ∧ ∀ x : EuclideanSpace ℝ (Fin d), ‖x‖ < ρ → ∃ g : Formalism.REAL.UJ ε, uMat g - 1 ∈ A ∧ Real.sqrt (Formalism.REAL.hs (uMat g - 1)) < δ ∧ (WithLp.toLp 2 (fun i => (((uMat g - 1) * (E i)ᴴ).trace).re) : EuclideanSpace ℝ (Fin d)) = x := by
  first | exact @GlobalTheory.GaugeSubChartSurj.chart_surj | exact GlobalTheory.GaugeSubChartSurj.chart_surj | (intros; apply GlobalTheory.GaugeSubChartSurj.chart_surj <;> assumption)
end _root_.GlobalTheory.T
