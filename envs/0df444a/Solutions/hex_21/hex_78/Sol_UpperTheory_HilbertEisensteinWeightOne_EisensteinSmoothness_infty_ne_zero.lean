-- Prove2me | solution 1 for UpperTheory.HilbertEisensteinWeightOne.EisensteinSmoothness.infty_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T11:20:18.713621+00:00
-- url     : https://prove2.me/submissions/5cb208ef-d375-4d41-b5b5-56421fffe829

import Mathlib
import Definitions.hex_42.hex_f4.Def_PositivityTheory_AutomorphicForms_PublishedInputs_HilbertEisenstein_HasFDerivAtIntegralSchwartzBilin

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology
open scoped SchwartzMap ContDiff
noncomputable section
open UpperTheory UpperTheory.HilbertEisensteinWeightOne UpperTheory.HilbertEisensteinWeightOne.EisensteinSmoothness
set_option linter.unusedSectionVars false
variable {α : Type*} [MeasurableSpace α] {μ : Measure α}
  {V X : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
namespace UpperTheory.HilbertEisensteinWeightOne.EisensteinSmoothness
theorem _root_.solution : (∞ : WithTop ℕ∞) ≠ 0 := by simp
end UpperTheory.HilbertEisensteinWeightOne.EisensteinSmoothness
