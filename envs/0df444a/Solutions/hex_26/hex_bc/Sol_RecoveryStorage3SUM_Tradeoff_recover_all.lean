-- Prove2me | solution 1 for RecoveryStorage3SUM.Tradeoff.recover_all
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T17:58:09.524335+00:00
-- url     : https://prove2.me/submissions/2e228244-c3fa-4d12-b35f-5dd239ce59d2

import Mathlib

set_option autoImplicit false

theorem solution (A B Ahat Cstar : Finset ℤ) (p r : ℤ) (hA : Ahat ⊆ A)
    (hcov : ∀ x ∈ (A ×ˢ B).filter (fun x => (x.1 + x.2) % p = r ∧ x.1 + x.2 ∉ Cstar), x.1 ∈ Ahat) :
    (Ahat ×ˢ B).filter (fun x => (x.1 + x.2) % p = r ∧ x.1 + x.2 ∉ Cstar) =
      (A ×ˢ B).filter (fun x => (x.1 + x.2) % p = r ∧ x.1 + x.2 ∉ Cstar) := by
  ext x
  constructor
  · intro hx
    rw [Finset.mem_filter, Finset.mem_product] at hx ⊢
    exact ⟨⟨hA hx.1.1, hx.1.2⟩, hx.2⟩
  · intro hx
    have h1 := hcov x hx
    rw [Finset.mem_filter, Finset.mem_product] at hx ⊢
    exact ⟨⟨h1, hx.1.2⟩, hx.2⟩
