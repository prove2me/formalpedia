-- Prove2me | solution 1 for Kyprianou.Ch09.Games.bvIntegerDivergenceExtendsToPhysicalTimeV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T19:08:38.55548+00:00
-- url     : https://prove2.me/submissions/b8bd38d1-e500-4ad9-8d8e-a214786bc8e4

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Algebra.Order.Floor.Semiring

open Filter
open scoped NNReal
set_option autoImplicit false

/-- An increasing-loss path with linear nonnegative drift cannot dip more
than one drift unit below its value at the next integer. Integer-time
divergence therefore extends to physical time. -/
theorem solution (X S : ℝ≥0 → ℝ) (d : ℝ) (hd : 0 ≤ d)
    (hX : ∀ t : ℝ≥0, X t = d * (t:ℝ) - S t)
    (hS : Monotone S)
    (hT : Tendsto (fun n : ℕ => X (n:ℝ≥0)) atTop atTop) :
    Tendsto X atTop atTop := by
  apply tendsto_atTop.2
  intro A
  have hf := hT.eventually (eventually_ge_atTop (A+d))
  obtain ⟨N,hN⟩ := eventually_atTop.1 hf
  filter_upwards [eventually_ge_atTop (N:ℝ≥0)] with t ht
  let n := Nat.ceil (t:ℝ)
  have hn' : (t:ℝ) ≤ (n:ℝ) := Nat.le_ceil (t:ℝ)
  have hn : t ≤ (n:ℝ≥0) := NNReal.coe_le_coe.mp (by simpa only [NNReal.coe_natCast] using hn')
  have hNn : N ≤ n := by exact_mod_cast ht.trans hn
  have htn : (n:ℝ) ≤ (t:ℝ)+1 := (Nat.ceil_lt_add_one t.2).le
  have hh : X n - d ≤ X t := by
    rw [hX (n:ℝ≥0), hX t, NNReal.coe_natCast]
    have hd' := mul_le_mul_of_nonneg_left htn hd
    linarith [hS hn]
  linarith [hN n hNn]
