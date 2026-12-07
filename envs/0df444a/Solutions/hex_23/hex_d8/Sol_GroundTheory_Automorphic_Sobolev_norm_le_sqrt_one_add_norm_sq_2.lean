-- Prove2me | solution 2 for GroundTheory.Automorphic.Sobolev.norm_le_sqrt_one_add_norm_sq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T04:25:55.114202+00:00
-- url     : https://prove2.me/submissions/125ec9ac-12bf-4d7b-9bf2-9b13d6fe107e

import Mathlib
import Definitions.hex_0e.hex_02.Def_GroundTheory_AutomorphicForms_PartialDifferential_EllipticOperators
import Definitions.hex_7a.hex_e0.Def_GroundTheory_AutomorphicForms_PartialDifferential_EllipticLocal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.Sobolev
open TemperedDistribution MeasureTheory FourierTransform LineDeriv
open scoped SchwartzMap ENNReal ContDiff
noncomputable section
set_option linter.unusedSectionVars false
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
theorem solution (ξ : E) : ‖ξ‖ ≤ Real.sqrt (1 + ‖ξ‖ ^ 2) := by 
  exact Real.le_sqrt_of_sq_le (by linarith)
