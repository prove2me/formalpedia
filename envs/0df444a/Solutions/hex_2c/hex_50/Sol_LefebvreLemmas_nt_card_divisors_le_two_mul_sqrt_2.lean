-- Prove2me | solution 2 for LefebvreLemmas.nt_card_divisors_le_two_mul_sqrt
-- status  : ACCEPTED   (prove)
-- author  : @Secousses
-- created : 2026-12-11T17:36:49.62646+00:00
-- url     : https://prove2.me/submissions/f84687a0-9bb1-45e7-a530-6d75adb5e30b

import Mathlib

set_option autoImplicit false

theorem solution (n : ℕ) : n.divisors.card ≤ 2 * Nat.sqrt n := by
  set s := Nat.sqrt n
  have hsub : n.divisors ⊆ Finset.Icc 1 s ∪ (Finset.Icc 1 s).image (fun e => n / e) := by
    intro d hd
    rw [Nat.mem_divisors] at hd
    obtain ⟨⟨e, he⟩, hn0⟩ := hd
    have hd0 : 0 < d := Nat.pos_of_ne_zero (by rintro rfl; simp at he; exact hn0 he)
    have he0 : 0 < e := Nat.pos_of_ne_zero (by rintro rfl; simp at he; exact hn0 he)
    rw [Finset.mem_union, Finset.mem_Icc, Finset.mem_image]
    by_cases hds : d ≤ s
    · exact Or.inl ⟨hd0, hds⟩
    · right
      refine ⟨e, Finset.mem_Icc.2 ⟨he0, ?_⟩, ?_⟩
      · by_contra hes
        have h1 : n < (s + 1) * (s + 1) := Nat.lt_succ_sqrt n
        have : (s + 1) * (s + 1) ≤ d * e := Nat.mul_le_mul (by omega) (by omega)
        rw [← he] at this
        omega
      · rw [he, Nat.mul_div_cancel _ he0]
  calc n.divisors.card ≤ (Finset.Icc 1 s ∪ (Finset.Icc 1 s).image (fun e => n / e)).card :=
        Finset.card_le_card hsub
    _ ≤ (Finset.Icc 1 s).card + ((Finset.Icc 1 s).image (fun e => n / e)).card :=
        Finset.card_union_le _ _
    _ ≤ (Finset.Icc 1 s).card + (Finset.Icc 1 s).card := Nat.add_le_add_left Finset.card_image_le _
    _ = 2 * s := by simp; ring
