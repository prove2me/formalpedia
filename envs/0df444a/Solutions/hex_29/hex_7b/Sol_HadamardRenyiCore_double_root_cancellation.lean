-- Prove2me | solution 1 for HadamardRenyiCore.double_root_cancellation
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T16:56:53.952347+00:00
-- url     : https://prove2.me/submissions/3074c443-2501-466a-9eea-00d3a01933c2

import Mathlib
import Definitions.hex_f5.hex_e7.Def_HadamardRenyiCore_996SP0

open HadamardRenyiCore

theorem solution (X D : Int) :
    (D * D + X * X) - 2 * (D * X) = (D - X) * (D - X) ∧ 0 ≤ (D * D + X * X) - 2 * (D * X) := by
  have h : (D * D + X * X) - 2 * (D * X) = (D - X) * (D - X) := by ring
  exact ⟨h, by rw [h]; exact mul_self_nonneg _⟩
