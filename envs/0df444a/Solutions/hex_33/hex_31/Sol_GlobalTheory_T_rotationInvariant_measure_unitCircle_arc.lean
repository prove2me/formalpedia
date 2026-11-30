-- Prove2me | solution 1 for GlobalTheory.T.rotationInvariant_measure_unitCircle_arc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T05:03:22.320135+00:00
-- url     : https://prove2.me/submissions/67ddfb70-6f36-49e2-9010-3fceabfbc273

import Mathlib
import Definitions.hex_d3.hex_77.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RotationInvariantMeasureUnitCircleArc
import Definitions.hex_20.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BlkExt
import Definitions.hex_7b.hex_90.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RotationInvariantMeasureUnitCircleArcStatement
import Theorems.hex_a8.hex_f5.Thm_GlobalTheory_CircleArc_measure_arc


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
theorem _root_.solution : ∀ (τ : Measure ℂ) (ρ : ℝ), τ Set.univ < ⊤ → τ {z | ‖z‖ ≠ 1} = 0 → (∀ u : ℂ, ‖u‖ = 1 → τ.map (fun z => u * z) = τ) → 0 < ρ → ρ ≤ Real.pi → τ ((fun θ : ℝ => Complex.exp (θ * Complex.I)) '' Metric.ball 0 ρ) = τ Set.univ * ENNReal.ofReal (ρ / Real.pi) := by
  first | exact @GlobalTheory.CircleArc.measure_arc | exact GlobalTheory.CircleArc.measure_arc | (intros; apply GlobalTheory.CircleArc.measure_arc <;> assumption)
end _root_.GlobalTheory.T
