-- Prove2me | solution 1 for PvsNP.joint_check_support_bound
-- status  : ACCEPTED   (prove)
-- author  : @Jie Luo
-- created : 2026-11-27T21:22:53.114866+00:00
-- url     : https://prove2.me/submissions/2ed6b03b-b1eb-452b-858d-65eaf31ecd44

import Mathlib

set_option autoImplicit false

theorem solution {Row Col : Type*}
    [Fintype Row] [Fintype Col] [DecidableEq Row]
    (bits : Row → Col → Bool) (exempt : Finset Row) (minRows minCols : ℕ)
    (nonzero : ∃ r c, bits r c = true)
    (columns : ∀ c, (∃ r, bits r c = true) →
      minRows ≤ (Finset.univ.filter (fun r => bits r c = true)).card)
    (rows : ∀ r, r ∉ exempt → (∃ c, bits r c = true) →
      minCols ≤ (Finset.univ.filter (fun c => bits r c = true)).card) :
    (minRows - exempt.card) * minCols ≤
      ∑ r : Row, (Finset.univ.filter (fun c => bits r c = true)).card := by
  classical
  let active := (Finset.univ : Finset Row).filter (fun r => ∃ c, bits r c = true)
  obtain ⟨r, c, hrc⟩ := nonzero
  have many : minRows ≤ active.card :=
    (columns c ⟨r, hrc⟩).trans (Finset.card_le_card fun i hi =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨c, (Finset.mem_filter.mp hi).2⟩⟩)
  have kept : minRows - exempt.card ≤ (active \ exempt).card :=
    (Nat.sub_le_sub_right many _).trans (Finset.le_card_sdiff exempt active)
  calc
    _ ≤ (active \ exempt).card * minCols := Nat.mul_le_mul_right _ kept
    _ = ∑ _i ∈ active \ exempt, minCols := by simp
    _ ≤ ∑ i ∈ active \ exempt, (Finset.univ.filter (fun j => bits i j = true)).card := by
      apply Finset.sum_le_sum
      intro i hi
      obtain ⟨inActive, notExempt⟩ := Finset.mem_sdiff.mp hi
      exact rows i notExempt (Finset.mem_filter.mp inActive).2
    _ ≤ _ := Finset.sum_le_sum_of_subset (Finset.subset_univ _)

#print axioms solution
