-- Prove2me | solution 2 for ThreeSum.Parameters.power_initial_entropy
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T03:17:05.80047+00:00
-- url     : https://prove2.me/submissions/ea046da2-97b4-48ae-ac4c-c9897910260f

import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Definitions.hex_be.hex_4f.Def_Submission_ThreeSum_Parameters
set_option autoImplicit false
noncomputable section
open ThreeSum ThreeSum.Parameters
open Set Real
set_option maxRecDepth 10000
set_option maxHeartbeats 0
set_option exponentiation.threshold 2048
theorem solution : (25 : ℕ) ^ 100 < 2 ^ 25 * 24 ^ 96 := by
  try intros
  first
  | positivity
  | exact mul_self_nonneg _
  | (simp only [← sq]; positivity)
  | norm_num
  | omega
  | linarith
  | nlinarith
  | (simp_all; first | positivity | linarith | omega | norm_num | nlinarith)
  | grind
