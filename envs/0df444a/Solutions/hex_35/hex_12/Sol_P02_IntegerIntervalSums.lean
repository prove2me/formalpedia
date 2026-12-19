-- Prove2me | solution 1 for P02_IntegerIntervalSums
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-12-18T21:05:01.770853+00:00
-- url     : https://prove2.me/submissions/93e5a7ef-48d9-4dbb-902a-131ea02902d7

import Definitions.hex_f0.hex_c3.Def_P02_IntegerIntervalSumsModel

namespace P02Intervals

theorem lower_le_upper {bs : List (ℤ × ℤ)}
    (h : ∀ b ∈ bs, b.1 ≤ b.2) : lower bs ≤ upper bs := by
  induction bs with
  | nil => simp [lower, upper]
  | cons b bs ih =>
    have hb : b.1 ≤ b.2 := h b (by simp)
    have hs : ∀ x ∈ bs, x.1 ≤ x.2 :=
      fun x hx => h x (List.mem_cons_of_mem _ hx)
    have hh := ih hs
    simp only [lower, upper]
    omega

theorem feasible_iff {bs : List (ℤ × ℤ)}
    (h : ∀ b ∈ bs, b.1 ≤ b.2) (t : ℤ) :
    feasible bs t ↔ lower bs ≤ t ∧ t ≤ upper bs := by
  induction bs generalizing t with
  | nil =>
    simp only [feasible, lower, upper]
    omega
  | cons b bs ih =>
    obtain ⟨lo, hi⟩ := b
    have hb : lo ≤ hi := h (lo, hi) (by simp)
    have hs : ∀ b ∈ bs, b.1 ≤ b.2 := by
      intro x hx
      exact h x (List.mem_cons_of_mem _ hx)
    have htail := lower_le_upper hs
    change (∃ x, lo ≤ x ∧ x ≤ hi ∧ feasible bs (t - x)) ↔
      lo + lower bs ≤ t ∧ t ≤ hi + upper bs
    constructor
    · rintro ⟨x, hx₁, hx₂, hx⟩
      have ⟨ht₁, ht₂⟩ := (ih hs (t-x)).1 hx
      omega
    · rintro ⟨ht₁, ht₂⟩
      let x := max lo (t - upper bs)
      have hxL : lo ≤ x := Int.le_max_left _ _
      have hxU : x ≤ hi := Int.max_le.mpr ⟨hb, by omega⟩
      have hright : t - upper bs ≤ x := Int.le_max_right _ _
      have hleft : x ≤ t - lower bs := Int.max_le.mpr ⟨by omega, by omega⟩
      exact ⟨x, hxL, hxU, (ih hs (t-x)).2 ⟨by omega, by omega⟩⟩

end P02Intervals

theorem solution : P02Intervals.Statement := @P02Intervals.feasible_iff
