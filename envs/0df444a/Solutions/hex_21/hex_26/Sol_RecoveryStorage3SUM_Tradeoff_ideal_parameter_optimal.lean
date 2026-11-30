-- Prove2me | solution 1 for RecoveryStorage3SUM.Tradeoff.ideal_parameter_optimal
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T18:31:22.963312+00:00
-- url     : https://prove2.me/submissions/70576e64-9fc3-4d74-b9ed-c32b35cfe326

import Mathlib

set_option autoImplicit false

theorem solution (Q : ℝ) :
    (∀ δ t : ℝ, 2 - δ ≤ Q → 1 + δ + t ≤ Q → 5 - 2 * Q ≤ 2 - t) ∧
      (2 - (2 - Q) ≤ Q ∧ 1 + (2 - Q) + (2 * Q - 3) ≤ Q ∧ 2 - (2 * Q - 3) = 5 - 2 * Q) := by
  refine ⟨fun δ t h1 h2 => by linarith, by linarith, by linarith, by ring⟩
