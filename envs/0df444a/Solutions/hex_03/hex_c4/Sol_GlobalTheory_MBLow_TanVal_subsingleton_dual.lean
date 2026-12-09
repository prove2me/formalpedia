-- Prove2me | solution 1 for GlobalTheory.MBLow.TanVal.subsingleton_dual
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-09T22:20:14.338059+00:00
-- url     : https://prove2.me/submissions/0faa3b27-d95b-49d5-adf7-63cbd0469360

import Mathlib
set_option autoImplicit false

theorem solution (K : Type) [Field K] : Subsingleton (PrimeSpectrum (DualNumber K)) := by
  have key : ∀ p : PrimeSpectrum (DualNumber K), p.asIdeal = IsLocalRing.maximalIdeal (DualNumber K) := by
    intro p
    apply le_antisymm (IsLocalRing.le_maximalIdeal p.isPrime.ne_top)
    rw [DualNumber.maximalIdeal_eq_span_singleton_eps, Ideal.span_le, Set.singleton_subset_iff]
    apply p.isPrime.mem_of_pow_mem 2
    simp [pow_two, DualNumber.eps_mul_eps]
  constructor
  intro p q
  ext1
  rw [key p, key q]
