-- Prove2me | solution 2 for GlobalTheory.GaussPairing.continuous_diagProd
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T11:22:49.840483+00:00
-- url     : https://prove2.me/submissions/58a1fa32-0522-4932-b169-5d45fea863a6

import Mathlib
import Definitions.hex_0f.hex_84.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PairInfApply
import Definitions.hex_41.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_GaussianPairingIntegralContDiffNeZeroDiag
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
noncomputable section
open GlobalTheory GlobalTheory.GaussPairing
open Metric Filter Topology
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
theorem solution (ys : List (V →L[ℝ] V →L[ℝ] ℂ)) : Continuous (diagProd ys) := by
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
  | (try unfold diagProd; first | fun_prop | continuity | measurability | simp_all | aesop)
