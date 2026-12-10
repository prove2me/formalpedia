-- Prove2me | solution 1 for Mata2024.Bridges.alternatingEpisodeCountDifference
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T17:43:50.756857+00:00
-- url     : https://prove2.me/submissions/d7f5b318-86b6-4d94-997d-931bbab16dd4

import Mathlib
open MeasureTheory Set Filter
open scoped ENNReal NNReal
set_option autoImplicit false
open scoped Classical

theorem solution (A B : ℕ → WithTop ℝ≥0)
    (hAB : ∀ n,A n ≤ B n ∧ B n ≤ A (n+1)) (t : ℝ≥0)
    (hF : ∃ N,∀ n ≥ N,(t:WithTop ℝ≥0)<A n ∧ (t:WithTop ℝ≥0)<B n) :
    (∑' n,if A n ≤ (t:WithTop ℝ≥0) then (1:ℝ≥0∞) else 0).toReal -
      (∑' n,if B n ≤ (t:WithTop ℝ≥0) then (1:ℝ≥0∞) else 0).toReal =
        if ∃ n, A n ≤ (t:WithTop ℝ≥0) ∧ (t:WithTop ℝ≥0)<B n then (1:ℝ) else 0 := by
  classical
  let T : WithTop ℝ≥0 := t
  let p (n : ℕ) : ℝ≥0∞ := if A n ≤ T then 1 else 0
  let q (n : ℕ) : ℝ≥0∞ := if B n ≤ T then 1 else 0
  let e (n : ℕ) : ℝ := if A n ≤ T ∧ T<B n then 1 else 0
  obtain ⟨N,hN⟩ := hF
  change ∀ n ≥ N,T<A n ∧ T<B n at hN
  have hp : ∀ n ∉ Finset.range N,p n=0 := by
    intro n hn
    simp [p,(hN n (by simpa using hn)).1.not_ge]
  have hq : ∀ n ∉ Finset.range N,q n=0 := by
    intro n hn
    simp [q,(hN n (by simpa using hn)).2.not_ge]
  have hpt : ∀ n,p n≠⊤ := by intro n; by_cases h : A n≤T <;> simp [p,h]
  have hqt : ∀ n,q n≠⊤ := by intro n; by_cases h : B n≤T <;> simp [q,h]
  change (∑' n,p n).toReal-(∑' n,q n).toReal =
    if ∃ n,A n≤T ∧ T<B n then 1 else 0
  rw [tsum_eq_sum hp,tsum_eq_sum hq,ENNReal.toReal_sum (fun n _ => hpt n),
    ENNReal.toReal_sum (fun n _ => hqt n),← Finset.sum_sub_distrib]
  have hpe (n : ℕ) : (p n).toReal-(q n).toReal=e n := by
    by_cases h : B n ≤ T
    · simp [p,q,e,h,(hAB n).1.trans h,h.not_gt]
    · simp only [p,q,e,h,if_false,ENNReal.toReal_zero,sub_zero,lt_of_not_ge h,and_true]
      split <;> simp
  simp_rw [hpe]
  have hmono : Monotone A := monotone_nat_of_le_succ (fun i => (hAB i).1.trans (hAB i).2)
  have hu {i j : ℕ} (hi : A i≤T ∧ T<B i) (hj : A j≤T ∧ T<B j) : i=j := by
    have H (i j : ℕ) (hij : i<j) (hi : A i≤T ∧ T<B i) (hj : A j≤T ∧ T<B j) : False :=
      (not_lt_of_ge ((hAB i).2.trans ((hmono (by omega : i+1≤j)).trans hj.1))) hi.2
    rcases lt_trichotomy i j with h|h|h
    · exact (H i j h hi hj).elim
    · exact h
    · exact (H j i h hj hi).elim
  by_cases he : ∃ n,A n≤T ∧ T<B n
  · obtain ⟨i,hi⟩ := he
    rw [if_pos ⟨i,hi⟩]
    have hni : i∈Finset.range N := by
      by_contra hn
      exact (hN i (by simpa using hn)).1.not_ge hi.1
    rw [Finset.sum_eq_single_of_mem i hni]
    · simp [e,hi]
    · intro j hj hji
      exact if_neg (fun h => hji (hu h hi))
  · rw [if_neg he]
    exact Finset.sum_eq_zero (fun n _ => if_neg (fun h => he ⟨n,h⟩))
