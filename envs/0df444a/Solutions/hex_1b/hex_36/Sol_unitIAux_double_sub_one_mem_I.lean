-- Prove2me | solution 1 for unitIAux.double_sub_one_mem_I
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T06:08:54.410192+00:00
-- url     : https://prove2.me/submissions/74d9b870-60d4-4adc-bf7d-09a0fef0efaf

import Mathlib.Topology.Connected.PathConnected
import Mathlib.Tactic
import Definitions.hex_5d.hex_ce.Def_Lean4_unit_interval_aux

set_option autoImplicit true
open scoped unitInterval
open unitIAux
namespace unitIAux
theorem _root_.solution {t : I} (ht : (2⁻¹ : ℝ) ≤ ↑t) : 2 * (t : ℝ) - 1 ∈ I := by
  constructor
  calc 0 = 2 * (2⁻¹ : ℝ) - 1 := by norm_num
       _ ≤ 2 * ↑t - 1        := sub_le_sub_right (mul_le_mul_of_nonneg_left ht (by norm_num)) 1
  calc 2 * (t : ℝ) - 1
      _ ≤ 2 * 1 - 1 := sub_le_sub_right (mul_le_mul_of_nonneg_left t.2.2 (by norm_num)) 1
      _ = 1         := by norm_num
end unitIAux
