-- Prove2me | solution 2 for GlobalTheory.LGrowth.measurable_summatory
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T11:10:24.279588+00:00
-- url     : https://prove2.me/submissions/668de705-0e26-4dbc-85df-81952627f405

import Mathlib
import Definitions.hex_a4.hex_29.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_DifferentiableAtMellinSummatory
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Complex DirichletCharacter ArithmeticFunction MeasureTheory
open GlobalTheory GlobalTheory.LGrowth
open Filter Topology Asymptotics
variable {f : ℕ → ℂ} {C : ℝ}
theorem solution (f : ℕ → ℂ) : Measurable (summatory f) := by
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
  | (try unfold summatory; first | fun_prop | continuity | measurability | simp_all | aesop)
