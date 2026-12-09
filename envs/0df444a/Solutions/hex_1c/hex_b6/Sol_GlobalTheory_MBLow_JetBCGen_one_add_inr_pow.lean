-- Prove2me | solution 1 for GlobalTheory.MBLow.JetBCGen.one_add_inr_pow
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-09T22:10:36.480597+00:00
-- url     : https://prove2.me/submissions/f240d3ed-bff9-447a-853e-7cc27ceb1a80

import Mathlib
open TrivSqZeroExt
theorem solution {K : Type} [Field K] (e : K) (M : ℕ) :
    ((1 : DualNumber K) + inr e) ^ M = 1 + inr ((M : K) * e) := by
  induction M with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, ih]
    ext <;> simp [add_mul, mul_add]
