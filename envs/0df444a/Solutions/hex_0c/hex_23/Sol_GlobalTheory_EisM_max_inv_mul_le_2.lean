-- Prove2me | solution 2 for GlobalTheory.EisM.max_inv_mul_le
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-11-29T16:12:09.085053+00:00
-- url     : https://prove2.me/submissions/21e51f51-0b83-4cd5-9f69-97556a70d93a

import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity


set_option autoImplicit false

theorem solution (r y : ℝ) (hr : 0 < r) (hy : 0 < y) :
    max (r * y) (r * y)⁻¹ ≤ max r r⁻¹ * max y y⁻¹ := by
  have hm : 0 ≤ max r r⁻¹ := le_trans hr.le (le_max_left _ _)
  apply max_le
  · exact mul_le_mul (le_max_left _ _) (le_max_left _ _) hy.le hm
  · rw [mul_inv_rev, mul_comm (y⁻¹) (r⁻¹)]
    exact mul_le_mul (le_max_right _ _) (le_max_right _ _) (inv_nonneg.mpr hy.le) hm
