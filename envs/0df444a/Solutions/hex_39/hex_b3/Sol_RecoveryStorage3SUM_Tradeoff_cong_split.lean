-- Prove2me | solution 1 for RecoveryStorage3SUM.Tradeoff.cong_split
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T21:04:07.542144+00:00
-- url     : https://prove2.me/submissions/9fc20a8b-43e8-49d1-b518-6cb2c9bd1ce5

import Mathlib

set_option autoImplicit false

theorem solution (P : Finset (ℤ × ℤ)) (Cstar : Finset ℤ) (c : ℤ) :
    P.card = (P.filter (fun x => x.1 + x.2 = c)).card +
      (P.filter (fun x => x.1 + x.2 ≠ c ∧ x.1 + x.2 ∈ Cstar)).card +
      (P.filter (fun x => x.1 + x.2 ≠ c ∧ x.1 + x.2 ∉ Cstar)).card := by
  simp only [ne_eq]
  have h1 := Finset.card_filter_add_card_filter_not (s := P) (fun x : ℤ × ℤ => x.1 + x.2 = c)
  have h2 := Finset.card_filter_add_card_filter_not
    (s := P.filter (fun x : ℤ × ℤ => ¬ x.1 + x.2 = c)) (fun x : ℤ × ℤ => x.1 + x.2 ∈ Cstar)
  rw [Finset.filter_filter, Finset.filter_filter] at h2
  omega
