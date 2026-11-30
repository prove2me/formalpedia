-- Prove2me | solution 1 for ColorfulSteinitz.barany_seminorm_example
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T19:01:18.202128+00:00
-- url     : https://prove2.me/submissions/5dac0c5d-f1f3-44df-b015-a4e523c1731e

import Mathlib

open Finset

namespace BSE

theorem geom_two (d : ℕ) : ∑ n ∈ range d, (2 : ℝ) ^ n = 2 ^ d - 1 := by
  induction d with
  | zero => simp
  | succ d ih => rw [sum_range_succ, ih, pow_succ]; ring

/-- at most one row index satisfies the correction condition for a fixed coordinate -/
theorem corr_le_one (d k s : ℕ) (t : Fin d) (f : Fin k → Fin d) :
    ∑ j : Fin k, (if ((f j : ℕ) < s ∧ (((j : ℕ) = d ∧ d / 2 ≤ (t : ℕ)) ∨
      ((j : ℕ) = d + 1 ∧ (t : ℕ) < d / 2))) then (1 : ℝ) else 0) ≤ 1 := by
  classical
  set N : ℕ := if d / 2 ≤ (t : ℕ) then d else d + 1 with hN
  calc ∑ j : Fin k, (if ((f j : ℕ) < s ∧ (((j : ℕ) = d ∧ d / 2 ≤ (t : ℕ)) ∨
        ((j : ℕ) = d + 1 ∧ (t : ℕ) < d / 2))) then (1 : ℝ) else 0)
      ≤ ∑ j : Fin k, (if (j : ℕ) = N then (1 : ℝ) else 0) := by
        apply sum_le_sum; intro j _
        split_ifs with h1 h2 <;> try norm_num
        apply h2
        rcases h1.2 with ⟨h3, h4⟩ | ⟨h3, h4⟩
        · simp [hN, h4, h3]
        · have : ¬ d / 2 ≤ (t : ℕ) := by omega
          simp [hN, this, h3]
    _ = ((univ.filter (fun j : Fin k => (j : ℕ) = N)).card : ℝ) := by rw [sum_boole]
    _ ≤ 1 := by
        have : (univ.filter (fun j : Fin k => (j : ℕ) = N)).card ≤ 1 := by
          rw [card_le_one]
          intro a ha b hb
          simp only [mem_filter] at ha hb
          exact Fin.ext (ha.2.trans hb.2.symm)
        exact_mod_cast this

end BSE

open BSE in
theorem solution (d k s : ℕ) (hk : d + 2 ≤ k) (hsd : s < d) (hs : 2 ^ d - 1 + s = k * d)
    (A : Fin k → Fin d → (Fin d → ℝ))
    (hA : ∀ j i t, A j i t =
      (if (j : ℕ) < d ∧ i = t then (2 : ℝ) ^ (j : ℕ) else 0) - 1 +
      (if (i : ℕ) < s ∧ (((j : ℕ) = d ∧ d / 2 ≤ (t : ℕ)) ∨ ((j : ℕ) = d + 1 ∧ (t : ℕ) < d / 2))
        then 1 else 0)) :
    (∑ j, ∑ i, A j i = 0) ∧
    (∀ j i, (∀ t, -1 ≤ A j i t) ∧ ∑ t, A j i t ≤ 2 ^ d) ∧
    ∀ (π : Fin k → Equiv.Perm (Fin d)) (c : Fin d),
      ∃ h : Fin d, (∑ j, A j (π j c)) h ≤ -((k : ℝ) - 2) := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · -- zero sum
    funext t
    simp only [Finset.sum_apply, Pi.zero_apply, hA]
    simp only [sum_add_distrib, sum_sub_distrib]
    have h1 : ∑ j : Fin k, ∑ i : Fin d, (if (j : ℕ) < d ∧ i = t then (2 : ℝ) ^ (j : ℕ) else 0) =
        2 ^ d - 1 := by
      have : ∀ j : Fin k, ∑ i : Fin d, (if (j : ℕ) < d ∧ i = t then (2 : ℝ) ^ (j : ℕ) else 0) =
          if (j : ℕ) < d then (2 : ℝ) ^ (j : ℕ) else 0 := by
        intro j
        by_cases hj : (j : ℕ) < d
        · simp [hj]
        · simp [hj]
      rw [sum_congr rfl (fun j _ => this j)]
      rw [Fin.sum_univ_eq_sum_range (fun n => if n < d then (2 : ℝ) ^ n else 0) k]
      rw [← sum_filter]
      have : (range k).filter (fun n => n < d) = range d := by
        ext n; simp only [mem_filter, mem_range]; omega
      rw [this, geom_two]
    have h3 : ∑ j : Fin k, ∑ i : Fin d, (if (i : ℕ) < s ∧ (((j : ℕ) = d ∧ d / 2 ≤ (t : ℕ)) ∨
        ((j : ℕ) = d + 1 ∧ (t : ℕ) < d / 2)) then (1 : ℝ) else 0) = s := by
      rw [sum_comm]
      have hrow : ∀ i : Fin d, ∑ j : Fin k, (if (i : ℕ) < s ∧ (((j : ℕ) = d ∧ d / 2 ≤ (t : ℕ)) ∨
          ((j : ℕ) = d + 1 ∧ (t : ℕ) < d / 2)) then (1 : ℝ) else 0) =
          if (i : ℕ) < s then 1 else 0 := by
        intro i
        by_cases hi : (i : ℕ) < s
        · simp only [hi, true_and, if_true]
          set N : ℕ := if d / 2 ≤ (t : ℕ) then d else d + 1 with hN
          have hNk : N < k := by simp only [hN]; split_ifs <;> omega
          rw [sum_eq_single ⟨N, hNk⟩]
          · rw [if_pos]
            simp only [hN]
            split_ifs with h <;> [exact Or.inl ⟨rfl, h⟩; exact Or.inr ⟨rfl, by omega⟩]
          · intro b _ hb
            rw [if_neg]
            rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
            · apply hb; apply Fin.ext; simp [hN, h2, h1]
            · apply hb; apply Fin.ext
              have : ¬ d / 2 ≤ (t : ℕ) := by omega
              simp [hN, this, h1]
          · simp
        · simp [hi]
      rw [sum_congr rfl (fun i _ => hrow i), sum_boole]
      have : (univ.filter (fun i : Fin d => (i : ℕ) < s)).card = s := by
        rw [Fin.card_filter_val_lt]
        omega
      rw [this]
    rw [h1, h3]
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    have hcast : ((2 ^ d - 1 + s : ℕ) : ℝ) = ((k * d : ℕ) : ℝ) := by rw [hs]
    have h2 : 1 ≤ 2 ^ d := Nat.one_le_two_pow
    push_cast [Nat.cast_sub h2] at hcast
    linarith
  · intro j i
    refine ⟨fun t => ?_, ?_⟩
    · rw [hA]
      have : (0 : ℝ) ≤ (if (j : ℕ) < d ∧ i = t then (2 : ℝ) ^ (j : ℕ) else 0) := by
        split_ifs <;> positivity
      have : (0 : ℝ) ≤ (if (i : ℕ) < s ∧ (((j : ℕ) = d ∧ d / 2 ≤ (t : ℕ)) ∨
          ((j : ℕ) = d + 1 ∧ (t : ℕ) < d / 2)) then (1 : ℝ) else 0) := by
        split_ifs <;> norm_num
      linarith
    · simp only [hA, sum_add_distrib, sum_sub_distrib]
      have e1 : ∑ t : Fin d, (if (j : ℕ) < d ∧ i = t then (2 : ℝ) ^ (j : ℕ) else 0) ≤ 2 ^ d := by
        by_cases hj : (j : ℕ) < d
        · simp only [hj, true_and, sum_ite_eq, mem_univ, if_true]
          exact pow_le_pow_right₀ (by norm_num) hj.le
        · simp [hj]
      have e3 : ∑ t : Fin d, (if (i : ℕ) < s ∧ (((j : ℕ) = d ∧ d / 2 ≤ (t : ℕ)) ∨
          ((j : ℕ) = d + 1 ∧ (t : ℕ) < d / 2)) then (1 : ℝ) else 0) ≤ ∑ _t : Fin d, (1 : ℝ) :=
        sum_le_sum (fun t _ => by split_ifs <;> norm_num)
      simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at e3 ⊢
      linarith
  · intro π c
    have hd : 0 < d := Fin.pos c
    set col : Fin k → Fin d := fun j => π j c with hcol
    have hS : ∀ t : Fin d, (∑ j, A j (col j)) t ≤
        ∑ j : Fin k, (if (j : ℕ) < d ∧ col j = t then (2 : ℝ) ^ (j : ℕ) else 0) - k + 1 := by
      intro t
      simp only [Finset.sum_apply, hA, sum_add_distrib, sum_sub_distrib, sum_const, card_univ,
        Fintype.card_fin, nsmul_eq_mul, mul_one]
      have := corr_le_one d k s t col
      linarith
    by_cases hall : ∀ h : Fin d, ∃ j : Fin k, (j : ℕ) < d ∧ col j = h
    · -- the first d rows hit every column, hence bijectively
      set g : Fin d → Fin d := fun j' => col ⟨j', by omega⟩ with hg
      have hsurj : Function.Surjective g := by
        intro h
        obtain ⟨j, hj, hjh⟩ := hall h
        exact ⟨⟨j, hj⟩, by simp [hg, hjh]⟩
      have hinj : Function.Injective g := Finite.injective_iff_surjective.mpr hsurj
      refine ⟨col ⟨0, by omega⟩, ?_⟩
      have hsum : ∑ j : Fin k, (if (j : ℕ) < d ∧ col j = col ⟨0, by omega⟩ then
          (2 : ℝ) ^ (j : ℕ) else 0) = 1 := by
        rw [sum_eq_single ⟨0, by omega⟩]
        · simp [hd]
        · intro b _ hb
          rw [if_neg]
          rintro ⟨hb1, hb2⟩
          have : g ⟨b, hb1⟩ = g ⟨0, hd⟩ := by simpa [hg] using hb2
          have := congrArg Fin.val (hinj this)
          exact hb (Fin.ext (by simpa using this))
        · simp
      have := hS (col ⟨0, by omega⟩)
      rw [hsum] at this
      simp only [hcol] at this ⊢
      linarith
    · push Not at hall
      obtain ⟨h, hh⟩ := hall
      refine ⟨h, ?_⟩
      have hsum : ∑ j : Fin k, (if (j : ℕ) < d ∧ col j = h then (2 : ℝ) ^ (j : ℕ) else 0) = 0 := by
        apply sum_eq_zero
        intro j _
        rw [if_neg]
        rintro ⟨h1, h2⟩
        exact hh j h1 h2
      have := hS h
      rw [hsum] at this
      simp only [hcol] at this ⊢
      linarith
