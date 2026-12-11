-- Prove2me | solution 2 for HadamardRenyiCore.double_root_cancellation
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T17:06:54.34628+00:00
-- url     : https://prove2.me/submissions/8c1c4aa1-2c66-41f3-bbbd-7435e45757f9

import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Definitions.hex_f5.hex_e7.Def_HadamardRenyiCore_996SP0

open HadamardRenyiCore

theorem solution (X D : Int) :
    (D * D + X * X) - 2 * (D * X) = (D - X) * (D - X) ∧ 0 ≤ (D * D + X * X) - 2 * (D * X) := by
  have h : (D * D + X * X) - 2 * (D * X) = (D - X) * (D - X) := by ring
  exact ⟨h, by rw [h]; exact mul_self_nonneg _⟩
