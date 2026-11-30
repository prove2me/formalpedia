-- Prove2me | solution 1 for mid_point_I
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T06:09:29.298614+00:00
-- url     : https://prove2.me/submissions/f35c2d76-2482-43cb-aa98-cafd173fb7d5

import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.UnitInterval
import Definitions.hex_67.hex_3b.Def_Lean4_fraction
import Definitions.hex_ca.hex_19.Def_Lean4_cover_lemma

set_option autoImplicit true
universe u
open scoped unitInterval
theorem _root_.solution {i n : ℕ} (hi : i < n) : (2 * i + 1 : ℝ)/(2 * n : ℝ) ∈ I := by
  have n_cast_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr (lt_of_le_of_lt (Nat.zero_le i) hi)
  have : 2 * i + 1 ≤ 2 * n := by linarith
  constructor
  · apply div_nonneg
    exact add_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg i)) (by norm_num)
    exact mul_nonneg (by norm_num) (Nat.cast_nonneg n)
  · refine' (div_le_one (mul_pos (by norm_num) n_cast_pos)).mpr _
    have hcast : (↑(2 * i + 1) : ℝ) ≤ ↑(2 * n) := Nat.cast_le.mpr this
    push_cast at hcast
    exact hcast
