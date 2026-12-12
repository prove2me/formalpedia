-- Prove2me | solution 4 for HadamardRenyiCore.double_root_cancellation
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T21:04:38.449314+00:00
-- url     : https://prove2.me/submissions/45cd881a-0f49-4732-9624-2960d110e183

import Definitions.hex_f5.hex_e7.Def_HadamardRenyiCore_996SP0
import Theorems.hex_1a.hex_75.Thm_HadamardRenyiCore_expand_sq_sub
import Theorems.hex_73.hex_10.Thm_HadamardRenyiCore_sq_nonneg

open HadamardRenyiCore

theorem solution (X D : Int) :
    (D * D + X * X) - 2 * (D * X) = (D - X) * (D - X) ∧ 0 ≤ (D * D + X * X) - 2 * (D * X) := by
  have hid : (D * D + X * X) - 2 * (D * X) = (D - X) * (D - X) := by
    rw [expand_sq_sub D X]; omega
  refine ⟨hid, ?_⟩
  rw [hid]
  exact sq_nonneg (D - X)
