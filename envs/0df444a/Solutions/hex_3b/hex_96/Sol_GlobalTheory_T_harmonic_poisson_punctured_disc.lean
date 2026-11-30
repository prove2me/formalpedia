-- Prove2me | solution 1 for GlobalTheory.T.harmonic_poisson_punctured_disc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T17:12:11.912615+00:00
-- url     : https://prove2.me/submissions/d91dc22a-b19c-46d9-a925-e635b522f44d

import Mathlib
import Definitions.hex_79.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarmonicPoissonPuncturedDisc
import Mathlib
import Definitions.hex_9b.hex_1b.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_PshPoisson
import Definitions.hex_30.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PshShiftA
import Definitions.hex_a3.hex_74.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarmonicPoissonPuncturedDiscStatement
import Theorems.hex_e8.hex_82.Thm_GlobalTheory_harmonic_punctured_eq_poissonInt


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology Set Metric MeasureTheory ReciprocityTheory.AnForm
open scoped ContDiff
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (R : ℝ) (f : ℂ → ℝ), 0 < R → R ≤ 1 → InnerProductSpace.HarmonicOnNhd f (Metric.closedBall 0 R \ {0}) → (∀ ε : ℝ, 0 < ε → ∃ K : ℝ, ∀ z ∈ Metric.closedBall (0 : ℂ) R, z ≠ 0 → |f z| ≤ K - ε * Real.log ‖z‖) → ∀ w ∈ Metric.ball (0 : ℂ) R, w ≠ 0 → f w = ReciprocityTheory.AnForm.A.poissonInt f R w := by
  first | exact @GlobalTheory.harmonic_punctured_eq_poissonInt | exact GlobalTheory.harmonic_punctured_eq_poissonInt | (intros; apply GlobalTheory.harmonic_punctured_eq_poissonInt <;> assumption)
end _root_.GlobalTheory.T
