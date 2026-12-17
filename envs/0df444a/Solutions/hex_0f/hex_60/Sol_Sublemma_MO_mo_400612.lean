-- Prove2me | solution 1 for Sublemma.MO.mo_400612
-- status  : ACCEPTED   (prove)
-- author  : @1-13rm0d
-- created : 2026-12-16T23:57:52.644579+00:00
-- url     : https://prove2.me/submissions/198562d7-91ac-4583-84cc-d244369f321c

import Mathlib

set_option autoImplicit false

theorem solution : ∀ n m : ℕ, 2 ≤ n → n ≤ 25 → 1 ≤ m → (2 ^ n - 1) ∣ (3 ^ m - 1) → n < m := by
  have key : ∀ n ∈ Finset.Icc 2 25, ∀ m ∈ Finset.Icc 1 n, ¬ (2 ^ n - 1) ∣ (3 ^ m - 1) := by
    decide +kernel
  intro n m h2 h25 h1 hd
  by_contra hc
  exact key n (Finset.mem_Icc.2 ⟨h2, h25⟩) m (Finset.mem_Icc.2 ⟨h1, by omega⟩) hd
