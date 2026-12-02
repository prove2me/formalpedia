-- Prove2me | solution 1 for SubstitutePricing.Unified.value_step
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-02T16:07:08.490986+00:00
-- url     : https://prove2.me/submissions/c9eefad8-55b1-4089-8a0b-c7cd95cd9f39

import Theorems.hex_13.hex_69.Thm_SubstitutePricing_Unified_proposition_1

open SubstitutePricing.Unified

theorem solution (M : Model) (hM : M.Assumptions) (t : ℕ) (ht : 1 ≤ t)
    (x : Fin M.n → ℕ) (hx : (M.S x).Nonempty) :
    ∀ ms : ℕ → ℝ,
      (∀ s ∈ Finset.Icc 1 t, M.marginLHS (ms s) = M.sigmaU s x) →
      M.piU t x = M.lam * ∑ s ∈ Finset.Icc 1 t, (ms s - M.μ) := by
  exact (proposition_1 M hM t ht x hx).2.2
