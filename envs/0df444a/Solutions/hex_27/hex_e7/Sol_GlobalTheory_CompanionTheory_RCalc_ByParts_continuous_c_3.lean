-- Prove2me | solution 3 for GlobalTheory.CompanionTheory.RCalc.ByParts.continuous_c
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T11:08:25.49478+00:00
-- url     : https://prove2.me/submissions/f152beed-50fc-4ca7-9f6c-9759fdc5cc3c

import Mathlib
import Definitions.hex_15.hex_c0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DifferentiableAtOfSmooth
import Definitions.hex_ef.hex_ea.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LengthFunctionFactsHoldStatement
import Definitions.hex_73.hex_6f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GeneralLinearGroupUnimodularStatement
import Definitions.hex_ac.hex_85.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousOnFderivApply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Set Filter Topology
open scoped ContDiff
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RCalc GlobalTheory.CompanionTheory.RCalc.ByParts
open PositivityTheory.RgTw (Mat G)
open PositivityTheory.RgBcC
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {n : ℕ}
theorem solution (X : Mat n) : Continuous (c X) := by
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
