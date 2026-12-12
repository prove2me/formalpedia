-- Prove2me | solution 1 for Formalism.L2.Ker.Cd.PairingIndexBounds.Eq.SquareSplitPairs.negpow
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T07:32:11.377534+00:00
-- url     : https://prove2.me/submissions/4fe943c1-c86d-4eae-87df-58a191183505

import Mathlib

theorem solution (b : ℤ) : ((-1 : ℂ) ^ b) = Complex.exp ((Real.pi : ℂ) * Complex.I * (b : ℂ)) := by
  rw [mul_comm, Complex.exp_int_mul, Complex.exp_pi_mul_I]
