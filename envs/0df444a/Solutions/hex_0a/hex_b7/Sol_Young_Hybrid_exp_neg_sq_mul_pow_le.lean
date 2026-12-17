-- Prove2me | solution 1 for Young.Hybrid.exp_neg_sq_mul_pow_le
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:41:35.487675+00:00
-- url     : https://prove2.me/submissions/16482ba5-9421-4db6-926c-20429dee5354

/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Definitions.hex_9d.hex_4e.Def_Young_Hybrid_GaussWeight
import Definitions.hex_d9.hex_51.Def_Young_Hybrid_Gaussian
import Mathlib

/-!
# Contour shifts against the Gaussian Mellin weight (Theorem 1.5, stages D and E)

`gauss_shift`: let `σ₀ < s₀ < σ₁` (with `s₀` real) and `Z = E/(s - s₀) + F` on an open set
containing the closed strip `σ₀ ≤ Re s ≤ σ₁`, with `E, F` holomorphic there and
`‖Z(s)‖ ≤ K (1 + |Im s|)^A` on the strip for `|Im s| ≥ 1`. Then
`∫ w̃(σ₁ + iy) X^{σ₁+iy} Z(σ₁ + iy) dy = 2π w̃(s₀) X^{s₀} E(s₀) + ∫ w̃(σ₀ + iy) X^{σ₀+iy} Z(σ₀ + iy) dy`.

Only polynomial growth of `Z` is needed, because `|w̃(σ + iy)| ≍ exp((σ² - y²)/4)`.
-/

open MeasureTheory Set Complex Filter Topology

namespace Young.Hybrid












end Young.Hybrid



open MeasureTheory Set Complex Filter Topology
open Young
open Young.Hybrid

/-- `e^{-y²/4} (1 + |y|)^n ≤ n! e²`. -/
theorem solution (n : ℕ) (y : ℝ) :
    Real.exp (-(y ^ 2) / 4) * (1 + |y|) ^ n ≤ n.factorial * Real.exp 2 := by
  have h1 : (1 + |y|) ^ n ≤ n.factorial * Real.exp (1 + |y|) := by
    have := Real.pow_div_factorial_le_exp (x := 1 + |y|) (by positivity) n
    rw [div_le_iff₀ (by exact_mod_cast Nat.factorial_pos n)] at this
    linarith
  have h2 : Real.exp (-(y ^ 2) / 4) * Real.exp (1 + |y|) ≤ Real.exp 2 := by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have : |y| ^ 2 = y ^ 2 := sq_abs y
    nlinarith [sq_nonneg (|y| - 2)]
  calc Real.exp (-(y ^ 2) / 4) * (1 + |y|) ^ n
      ≤ Real.exp (-(y ^ 2) / 4) * (n.factorial * Real.exp (1 + |y|)) :=
        mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
    _ = n.factorial * (Real.exp (-(y ^ 2) / 4) * Real.exp (1 + |y|)) := by ring
    _ ≤ n.factorial * Real.exp 2 :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
