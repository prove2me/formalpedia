-- Prove2me | solution 1 for RecoveryStorage3SUM.Tradeoff.four_cases
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T08:59:14.153898+00:00
-- url     : https://prove2.me/submissions/6d4dcf5a-1f4e-4c35-a159-93ddb94a91b2

import Mathlib
set_option autoImplicit false
theorem solution (S : Finset ((ℤ × ℤ) × (ℤ × ℤ))) :
    S.card =
      (S.filter (fun x => x.1.1 = x.2.1 ∧ x.1.1 + x.1.2 = x.2.1 + x.2.2)).card +
      (S.filter (fun x => x.1.1 ≠ x.2.1 ∧ x.1.1 + x.1.2 = x.2.1 + x.2.2)).card +
      (S.filter (fun x => x.1.1 = x.2.1 ∧ x.1.1 + x.1.2 ≠ x.2.1 + x.2.2)).card +
      (S.filter (fun x => x.1.1 ≠ x.2.1 ∧ x.1.1 + x.1.2 ≠ x.2.1 + x.2.2)).card := by
  have h1 := Finset.card_filter_add_card_filter_not (s := S)
    (p := fun x : (ℤ × ℤ) × (ℤ × ℤ) => x.1.1 + x.1.2 = x.2.1 + x.2.2)
  have h2 := Finset.card_filter_add_card_filter_not
    (s := S.filter (fun x : (ℤ × ℤ) × (ℤ × ℤ) => x.1.1 + x.1.2 = x.2.1 + x.2.2))
    (p := fun x : (ℤ × ℤ) × (ℤ × ℤ) => x.1.1 = x.2.1)
  have h3 := Finset.card_filter_add_card_filter_not
    (s := S.filter (fun x : (ℤ × ℤ) × (ℤ × ℤ) => ¬ (x.1.1 + x.1.2 = x.2.1 + x.2.2)))
    (p := fun x : (ℤ × ℤ) × (ℤ × ℤ) => x.1.1 = x.2.1)
  simp only [Finset.filter_filter] at h2 h3
  have e1 : S.filter (fun x => x.1.1 + x.1.2 = x.2.1 + x.2.2 ∧ x.1.1 = x.2.1) =
      S.filter (fun x => x.1.1 = x.2.1 ∧ x.1.1 + x.1.2 = x.2.1 + x.2.2) :=
    Finset.filter_congr (fun x _ => and_comm)
  have e2 : S.filter (fun x => x.1.1 + x.1.2 = x.2.1 + x.2.2 ∧ ¬ x.1.1 = x.2.1) =
      S.filter (fun x => x.1.1 ≠ x.2.1 ∧ x.1.1 + x.1.2 = x.2.1 + x.2.2) :=
    Finset.filter_congr (fun x _ => and_comm)
  have e3 : S.filter (fun x => ¬ (x.1.1 + x.1.2 = x.2.1 + x.2.2) ∧ x.1.1 = x.2.1) =
      S.filter (fun x => x.1.1 = x.2.1 ∧ x.1.1 + x.1.2 ≠ x.2.1 + x.2.2) :=
    Finset.filter_congr (fun x _ => and_comm)
  have e4 : S.filter (fun x => ¬ (x.1.1 + x.1.2 = x.2.1 + x.2.2) ∧ ¬ x.1.1 = x.2.1) =
      S.filter (fun x => x.1.1 ≠ x.2.1 ∧ x.1.1 + x.1.2 ≠ x.2.1 + x.2.2) :=
    Finset.filter_congr (fun x _ => and_comm)
  rw [e1, e2] at h2
  rw [e3, e4] at h3
  omega
