-- Prove2me | solution 2 for ThreeSum.Parameters.power_tangent_right
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T04:47:47.865199+00:00
-- url     : https://prove2.me/submissions/15b9f284-294f-43de-b812-3c2f408da8f0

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
set_option maxHeartbeats 120000
set_option exponentiation.threshold 2048
theorem solution :
    (10000 : ℕ) ^ 500 < 2 ^ 1413 * 1411 ^ 500 := by
  try intros
  first | positivity | exact mul_self_nonneg _ | exact sq_nonneg _ | norm_num | omega | linarith | exact le_rfl | exact bot_le | simp_all
