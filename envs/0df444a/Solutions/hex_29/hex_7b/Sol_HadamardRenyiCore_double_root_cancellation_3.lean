-- Prove2me | solution 3 for HadamardRenyiCore.double_root_cancellation
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T17:27:06.751043+00:00
-- url     : https://prove2.me/submissions/eda8e5db-b9c0-4b37-b74c-e217b879f1f8

import Mathlib
import Definitions.hex_f5.hex_e7.Def_HadamardRenyiCore_996SP0

open HadamardRenyiCore

theorem solution (X D : Int) :
    (D * D + X * X) - 2 * (D * X) = (D - X) * (D - X) ∧ 0 ≤ (D * D + X * X) - 2 * (D * X) := by
  refine ⟨by ring, ?_⟩
  nlinarith [sq_nonneg (D - X)]
