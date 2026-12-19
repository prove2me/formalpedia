-- Prove2me | solution 1 for CarbonPricingTraffic.section_6_cordon_shortest_path
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T17:52:47.181372+00:00
-- url     : https://prove2.me/submissions/99a834c8-a130-4a17-9099-1009bcda3941

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

open CarbonPricingTraffic in
theorem solution (N : Inst) (hit : N.Path → Prop) [DecidablePred hit]
    (τ : N.Flow → N.Flow) (x : N.Flow) (i : N.I) (lam : ℝ) (hlam : 0 ≤ lam) :
    let cost : N.P i → ℝ := fun p => τ x ⟨i, p⟩ + lam * (if hit ⟨i, p⟩ then 1 else 0)
    (∀ v : ℝ, (∀ q, v ≤ cost q) ↔
      (∀ q, ¬hit ⟨i, q⟩ → v ≤ τ x ⟨i, q⟩) ∧ ∀ q, v ≤ lam + τ x ⟨i, q⟩) ∧
    (∀ hne : (Finset.univ.filter (fun q : N.P i => ¬hit ⟨i, q⟩)).Nonempty,
      Finset.univ.inf' Finset.univ_nonempty cost =
        min (lam + Finset.univ.inf' Finset.univ_nonempty (fun q : N.P i => τ x ⟨i, q⟩))
          ((Finset.univ.filter (fun q : N.P i => ¬hit ⟨i, q⟩)).inf' hne
            (fun q : N.P i => τ x ⟨i, q⟩))) ∧
    ((∀ q, hit ⟨i, q⟩) →
      Finset.univ.inf' Finset.univ_nonempty cost =
        lam + Finset.univ.inf' Finset.univ_nonempty (fun q : N.P i => τ x ⟨i, q⟩)) := by
  intro cost
  have lb : ∀ v : ℝ, (∀ q, v ≤ cost q) ↔
      (∀ q, ¬hit ⟨i, q⟩ → v ≤ τ x ⟨i, q⟩) ∧ ∀ q, v ≤ lam + τ x ⟨i, q⟩ := by
    intro v
    constructor
    · intro h
      refine ⟨fun q hq => ?_, fun q => ?_⟩
      · have := h q
        simp only [cost, if_neg hq, mul_zero, add_zero] at this
        exact this
      · have := h q
        by_cases hq : hit ⟨i, q⟩
        · simp only [cost, if_pos hq, mul_one] at this; linarith
        · simp only [cost, if_neg hq, mul_zero, add_zero] at this; linarith
    · rintro ⟨h1, h2⟩ q
      by_cases hq : hit ⟨i, q⟩
      · simp only [cost, if_pos hq, mul_one]; linarith [h2 q]
      · simp only [cost, if_neg hq, mul_zero, add_zero]; exact h1 q hq
  -- characterize the infimum through lower bounds
  have infchar : ∀ (s : Finset (N.P i)) (hs : s.Nonempty) (f : N.P i → ℝ) (m : ℝ),
      (∃ q ∈ s, f q = m) → (∀ q ∈ s, m ≤ f q) → s.inf' hs f = m := by
    intro s hs f m ⟨q, hq, hqm⟩ hlow
    apply le_antisymm
    · rw [← hqm]; exact Finset.inf'_le _ hq
    · exact Finset.le_inf' _ _ fun q hq => hlow q hq
  refine ⟨lb, fun hne => ?_, fun hall => ?_⟩
  · set m := Finset.univ.inf' Finset.univ_nonempty (fun q : N.P i => τ x ⟨i, q⟩) with hm
    set A := (Finset.univ.filter (fun q : N.P i => ¬hit ⟨i, q⟩)).inf' hne
      (fun q : N.P i => τ x ⟨i, q⟩) with hA
    obtain ⟨q0, -, hq0⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
      (fun q : N.P i => τ x ⟨i, q⟩)
    obtain ⟨q1, hq1m, hq1⟩ := Finset.exists_mem_eq_inf' hne (fun q : N.P i => τ x ⟨i, q⟩)
    have hq1n : ¬hit ⟨i, q1⟩ := (Finset.mem_filter.1 hq1m).2
    have mle : ∀ q, m ≤ τ x ⟨i, q⟩ := fun q => Finset.inf'_le _ (Finset.mem_univ q)
    have Ale : ∀ q, ¬hit ⟨i, q⟩ → A ≤ τ x ⟨i, q⟩ := fun q hq =>
      Finset.inf'_le _ (Finset.mem_filter.2 ⟨Finset.mem_univ q, hq⟩)
    apply infchar
    · by_cases hc : lam + m ≤ A
      · rw [min_eq_left hc]
        by_cases h0 : hit ⟨i, q0⟩
        · refine ⟨q0, Finset.mem_univ _, ?_⟩
          simp only [cost, if_pos h0, mul_one]; rw [← hq0]; ring
        · refine ⟨q0, Finset.mem_univ _, ?_⟩
          simp only [cost, if_neg h0, mul_zero, add_zero]
          have : A ≤ τ x ⟨i, q0⟩ := Ale q0 h0
          linarith
      · push Not at hc
        rw [min_eq_right hc.le]
        refine ⟨q1, Finset.mem_univ _, ?_⟩
        simp only [cost, if_neg hq1n, mul_zero, add_zero]; exact hq1.symm
    · intro q _
      have hb := (lb (min (lam + m) A)).2 ⟨fun q hq => le_trans (min_le_right _ _) (Ale q hq),
        fun q => le_trans (min_le_left _ _) (by linarith [mle q])⟩
      exact hb q
  · apply infchar
    · obtain ⟨q0, -, hq0⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
        (fun q : N.P i => τ x ⟨i, q⟩)
      refine ⟨q0, Finset.mem_univ _, ?_⟩
      simp only [cost, if_pos (hall q0), mul_one]; rw [← hq0]; ring
    · intro q _
      simp only [cost, if_pos (hall q), mul_one]
      have : Finset.univ.inf' Finset.univ_nonempty (fun q : N.P i => τ x ⟨i, q⟩) ≤ τ x ⟨i, q⟩ :=
        Finset.inf'_le _ (Finset.mem_univ q)
      linarith
