-- Prove2me | solution 2 for ActuarialValuation.cm1NominalInterest_scale
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T06:34:38.507592+00:00
-- url     : https://prove2.me/submissions/6f5588d1-739c-4dc6-b81f-75ad879d1878

import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Definitions.hex_ab.hex_1d.Def_actuarial_cm1NominalInterest
open ActuarialValuation
set_option maxHeartbeats 120000
theorem solution (j m : ℝ) : cm1NominalInterest j m = m*j := by
  try intros
  first | rfl | trivial | assumption | omega | ring | abel | norm_num | positivity | exact mul_self_nonneg _ | linarith | exact le_rfl | exact bot_le | decide | simp | simp_all
