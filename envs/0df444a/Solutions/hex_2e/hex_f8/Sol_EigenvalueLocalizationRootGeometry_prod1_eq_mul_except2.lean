-- Prove2me | solution 1 for EigenvalueLocalizationRootGeometry.prod1_eq_mul_except2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T03:10:12.384872+00:00
-- url     : https://prove2.me/submissions/f9d897c6-8732-4437-af8c-a632c6d14970

import Mathlib.Tactic
import Definitions.hex_33.hex_af.Def_EigenvalueLocalizationRootGeometry_8A08AW

open EigenvalueLocalizationRootGeometry

theorem solution (x : Nat → Int) (i j : Nat) (hij : i < j) (n : Nat)
    (hi1 : 1 ≤ i) (hjn : j ≤ n) :
    prod1 x n = x i * x j * prodExcept2 x i j n := by
  have M : ∀ n, n < i → n < j → prod1 x n = prodExcept2 x i j n := by
    intro n
    induction n with
    | zero => intro _ _; rfl
    | succ n ih =>
      intro h1 h2
      simp only [prod1, prodExcept2]
      have hc : ¬ (n + 1 = i ∨ n + 1 = j) := by omega
      rw [if_neg hc, ih (by omega) (by omega)]
  have L : ∀ n, i ≤ n → n < j → prod1 x n = x i * prodExcept2 x i j n := by
    intro n
    induction n with
    | zero => intro h; omega
    | succ n ih =>
      intro h1 h2
      simp only [prod1, prodExcept2]
      have hc : ¬ (n + 1 = j) := by omega
      by_cases hi : i ≤ n
      · have hc' : ¬ (n + 1 = i ∨ n + 1 = j) := by omega
        rw [if_neg hc', ih hi (by omega)]; ring
      · have hi' : i = n + 1 := by omega
        have hc' : (n + 1 = i ∨ n + 1 = j) := Or.inl hi'.symm
        rw [if_pos hc', mul_one, M n (by omega) (by omega)]
        rw [← hi']; ring
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [prod1, prodExcept2]
    by_cases h : j ≤ n
    · have := ih h
      have hc : ¬ (n + 1 = i ∨ n + 1 = j) := by omega
      rw [if_neg hc, this]; ring
    · have hj : j = n + 1 := by omega
      have hc : (n + 1 = i ∨ n + 1 = j) := Or.inr hj.symm
      rw [if_pos hc, mul_one, L n (by omega) (by omega)]
      subst hj; ring
