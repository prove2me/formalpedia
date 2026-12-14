-- Prove2me | solution 1 for QMultiMean.display_3
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T13:13:35.124541+00:00
-- url     : https://prove2.me/submissions/0a174230-1ab3-4ab7-ac66-5b74094b8a26

import Mathlib
import Definitions.hex_52.hex_3c.Def_QMultiMean_FiniteRandomVariable
import Definitions.hex_ea.hex_cc.Def_QMultiMean_quantile

set_option autoImplicit false

open QMultiMean

private lemma strict_tail_lt {N : ℕ} (P Z : Fin (N + 1) → ℝ) {p b : ℝ}
    (hp : 0 < p) (hb : quantile P Z p ≤ b) :
    prob P (fun ω => b < Z ω) < p := by
  classical
  have nonempty (A : Fin (N + 1) → Prop) (hA : p ≤ prob P A) :
      (Finset.univ.filter A).Nonempty := by
    by_contra he
    rw [prob, Finset.not_nonempty_iff_eq_empty.mp he, Finset.sum_empty] at hA
    exact hp.not_ge hA
  have hbounded : BddAbove {x : ℝ | p ≤ prob P (fun ω => x ≤ Z ω)} := by
    obtain ⟨M, hM⟩ := Finite.bddAbove_range Z
    refine ⟨M, ?_⟩
    intro x hx
    obtain ⟨ω, hω⟩ := nonempty (fun ω => x ≤ Z ω) hx
    exact (Finset.mem_filter.mp hω).2.trans (hM (Set.mem_range_self ω))
  apply lt_of_not_ge
  intro h
  obtain ⟨ω, hω, hmin⟩ := Finset.exists_min_image _ Z (nonempty (fun i => b < Z i) h)
  have hlt : b < Z ω := (Finset.mem_filter.mp hω).2
  have heq : (fun i => b < Z i) = (fun i => Z ω ≤ Z i) := by
    funext i
    exact propext ⟨fun hi => hmin i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩),
      fun hi => hlt.trans_le hi⟩
  rw [heq] at h
  exact hlt.not_ge ((le_csSup hbounded h).trans hb)

theorem solution (d N : ℕ) (P : Fin (N + 1) → ℝ) (Y : Fin (N + 1) → Vec d) (hP : IsPMF P)
    (j : ℕ) (a' a : ℝ) (haa : a' < a)
    (hj : (j = 0 ∧ a' = 0) ∨ (1 ≤ j ∧ quantile P (fun ω => ‖Y ω‖) (2 / 2 ^ j) ≤ a')) :
    expect P (fun ω => ‖(1 / a) • trunc a' a (Y ω)‖) < 2 / 2 ^ j := by
  classical
  have htail : prob P (fun ω => a' < ‖Y ω‖) < 2 / 2 ^ j := by
    rcases hj with ⟨rfl, rfl⟩ | ⟨_, hq⟩
    · calc
        prob P (fun ω => 0 < ‖Y ω‖) ≤ ∑ ω, P ω :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun i _ _ => hP.1 i)
        _ = 1 := hP.2
        _ < 2 / 2 ^ (0 : ℕ) := by norm_num
    · exact strict_tail_lt P (fun ω => ‖Y ω‖) (by positivity) hq
  refine lt_of_le_of_lt ?_ htail
  unfold expect prob
  rw [Finset.sum_filter]
  apply Finset.sum_le_sum
  intro ω _
  dsimp only [QMultiMean.trunc]
  by_cases h : a' < ‖Y ω‖ ∧ ‖Y ω‖ ≤ a
  · rw [if_pos h.1, if_pos h, norm_smul, Real.norm_eq_abs, abs_div, abs_one,
      one_div, inv_mul_eq_div]
    exact mul_le_of_le_one_right (hP.1 ω)
      (div_le_one_of_le₀ (h.2.trans (le_abs_self _)) (abs_nonneg _))
  · rw [if_neg h, smul_zero, norm_zero, mul_zero]
    split
    · exact hP.1 ω
    · exact le_rfl
