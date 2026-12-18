-- Prove2me | solution 1 for ProperEqExtensive.CLF.fixed_point_solves
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T07:41:13.861981+00:00
-- url     : https://prove2.me/submissions/eb296b45-2a0e-42dc-a2fe-91b735efb65d

import Mathlib

theorem solution {m n : ℕ} (A : Fin m → Fin n → ℝ) (b h : Fin m → ℝ) (R : ℝ)
    (hfeas : ∃ y : Fin n → ℝ, (∀ k, |y k| ≤ R) ∧ ∀ i, 0 < h i → ∑ k, A i k * y k ≤ b i)
    (x : Fin n → ℝ)
    (hx : ∀ k, x k = max (-R) (min R (x k -
      ∑ i, min (max (h i) 0) (max (∑ l, A i l * x l - b i) 0) * A i k))) :
    (∀ k, |x k| ≤ R) ∧ ∀ i, 0 < h i → ∑ k, A i k * x k ≤ b i := by
  obtain ⟨y, hyR, hy⟩ := hfeas
  set lam : Fin m → ℝ := fun i => min (max (h i) 0) (max (∑ l, A i l * x l - b i) 0) with hlam
  set g : Fin n → ℝ := fun k => ∑ i, lam i * A i k with hg
  have hlam0 : ∀ i, 0 ≤ lam i := fun i => le_min (le_max_right _ _) (le_max_right _ _)
  have hbox : ∀ k, |x k| ≤ R := by
    intro k
    have hR : 0 ≤ R := le_trans (abs_nonneg _) (hyR k)
    rw [hx k, abs_le]
    constructor
    · exact le_max_left _ _
    · exact max_le (by linarith) (min_le_left _ _)
  -- coordinatewise: g k * (y k - x k) ≥ 0
  have hcoord : ∀ k, 0 ≤ g k * (y k - x k) := by
    intro k
    have hyk := abs_le.1 (hyR k)
    have hxk := hx k
    change x k = max (-R) (min R (x k - g k)) at hxk
    rcases lt_trichotomy (g k) 0 with hneg | hz | hpos
    · -- x k - g k > x k, so x k = R
      have : x k = R := by
        by_contra hne
        have h1 : x k < x k - g k := by linarith
        rcases le_total R (x k - g k) with hle | hle
        · rw [min_eq_left hle] at hxk
          have : max (-R) R = R ∨ max (-R) R = -R := by
            rcases le_total (-R) R with h2 | h2
            · left; exact max_eq_right h2
            · right; exact max_eq_left h2
          rcases this with h3 | h3
          · exact hne (hxk.trans h3)
          · rw [h3] at hxk; exact hne (by linarith [le_max_right (-R) R, hyk.1, hyk.2])
        · rw [min_eq_right hle] at hxk
          rcases le_total (-R) (x k - g k) with h2 | h2
          · rw [max_eq_right h2] at hxk; linarith
          · rw [max_eq_left h2] at hxk; linarith
      rw [this]; nlinarith [hyk.2]
    · rw [hz]; simp
    · have : x k = -R := by
        by_contra hne
        have h1 : x k - g k < x k := by linarith
        rcases le_total (-R) (min R (x k - g k)) with hle | hle
        · rw [max_eq_right hle] at hxk
          rcases le_total R (x k - g k) with h2 | h2
          · rw [min_eq_left h2] at hxk; linarith
          · rw [min_eq_right h2] at hxk; linarith
        · rw [max_eq_left hle] at hxk; exact hne hxk
      rw [this]; nlinarith [hyk.1]
  have hsum : 0 ≤ ∑ i, lam i * (∑ k, A i k * y k - ∑ k, A i k * x k) := by
    have : ∑ i, lam i * (∑ k, A i k * y k - ∑ k, A i k * x k) = ∑ k, g k * (y k - x k) := by
      simp only [hg, Finset.sum_mul, Finset.mul_sum, mul_sub, Finset.sum_sub_distrib]
      rw [Finset.sum_comm (f := fun i k => lam i * (A i k * y k))]
      rw [Finset.sum_comm (f := fun i k => lam i * (A i k * x k))]
      congr 1 <;> (apply Finset.sum_congr rfl; intro k _; apply Finset.sum_congr rfl; intro i _; ring)
    rw [this]; exact Finset.sum_nonneg fun k _ => hcoord k
  refine ⟨hbox, fun i hi => ?_⟩
  by_contra hviol
  push Not at hviol
  have hli : 0 < lam i := by
    simp only [hlam]
    exact lt_min (lt_max_of_lt_left hi) (lt_max_of_lt_left (by linarith))
  have hneg : lam i * (∑ k, A i k * y k - ∑ k, A i k * x k) < 0 :=
    mul_neg_of_pos_of_neg hli (by linarith [hy i hi])
  have hle : ∀ j, lam j * (∑ k, A j k * y k - ∑ k, A j k * x k) ≤ 0 := by
    intro j
    by_cases hj : lam j = 0
    · rw [hj]; simp
    · have hjpos : 0 < lam j := lt_of_le_of_ne (hlam0 j) (Ne.symm hj)
      have hhj : 0 < h j := by
        by_contra hc; push Not at hc
        have : lam j ≤ 0 := (min_le_left _ _).trans (by simp [max_eq_right hc])
        linarith
      have hvj : b j < ∑ k, A j k * x k := by
        by_contra hc; push Not at hc
        have : lam j ≤ 0 := (min_le_right _ _).trans (by rw [max_eq_right (by linarith)])
        linarith
      exact mul_nonpos_of_nonneg_of_nonpos (hlam0 j) (by linarith [hy j hhj])
  have : ∑ j, lam j * (∑ k, A j k * y k - ∑ k, A j k * x k) < ∑ _j : Fin m, (0 : ℝ) :=
    Finset.sum_lt_sum (fun j _ => hle j) ⟨i, Finset.mem_univ _, hneg⟩
  rw [Finset.sum_const_zero] at this
  linarith
