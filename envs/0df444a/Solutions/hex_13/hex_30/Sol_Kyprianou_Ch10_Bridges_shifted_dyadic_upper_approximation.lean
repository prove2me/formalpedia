-- Prove2me | solution 1 for Kyprianou.Ch10.Bridges.shifted_dyadic_upper_approximation
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-06T21:17:57.514044+00:00
-- url     : https://prove2.me/submissions/80872fde-fb03-4727-a4bb-67fbd410bb42

import Theorems.hex_5c.hex_6d.Thm_AvramDividend_Classical_dyadic_ceiling_nnreal_tendsto
import Theorems.hex_c2.hex_45.Thm_AvramDividend_Classical_dyadic_ceiling_time_ge_nnreal
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Algebra.Order.Floor.Semiring

set_option autoImplicit false
open Filter
open scoped NNReal Topology

theorem solution (t : ℝ≥0) :
    (∀ n : ℕ, t ≤
      ((Nat.ceil (t * (2 : ℝ≥0)^n) : ℝ≥0) + 1) / (2 : ℝ≥0)^n) ∧
    Tendsto (fun n : ℕ =>
      ((Nat.ceil (t * (2 : ℝ≥0)^n) : ℝ≥0) + 1) / (2 : ℝ≥0)^n) atTop (nhds t) := by
  have hceil (n : ℕ) : Nat.ceil (t * (2 : ℝ≥0)^n) = Nat.ceil ((t : ℝ) * (2 : ℝ)^n) := by
    apply Nat.le_antisymm
    · apply Nat.ceil_le.mpr
      exact_mod_cast (Nat.le_ceil ((t : ℝ) * (2 : ℝ)^n))
    · apply Nat.ceil_le.mpr
      exact_mod_cast (Nat.le_ceil (t * (2 : ℝ≥0)^n))
  simp only [hceil, add_div]
  constructor
  · intro n
    exact (AvramDividend.Classical.dyadic_ceiling_time_ge_nnreal t n).trans (le_self_add)
  · have hp : Tendsto (fun n : ℕ => ((2 : ℝ≥0)⁻¹)^n) atTop (nhds 0) :=
      NNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
    have h := (AvramDividend.Classical.dyadic_ceiling_nnreal_tendsto t).add hp
    simpa only [inv_pow, one_div, add_zero] using h
