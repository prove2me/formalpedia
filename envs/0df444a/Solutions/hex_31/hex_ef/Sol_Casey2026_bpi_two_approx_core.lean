-- Prove2me | solution 1 for Casey2026.bpi_two_approx_core
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-09T21:17:02.871293+00:00
-- url     : https://prove2.me/submissions/d06fc160-d8d4-43d8-a725-d226ad9206a1

import Definitions.hex_5b.hex_7d.Def_Casey2026_Defs
import Mathlib
open Casey2026

theorem solution {V C : Type*} [Fintype V] [Fintype C] [DecidableEq C] (E : Election V C) {W : Finset C} (h : BPI E W)
    {S : Finset V} {T : Finset C} (hS : S.Nonempty) (hsize : (T.card : ℚ) * quota E ≤ S.card) :
    ∃ i ∈ S, (E.approves i ∩ T).card ≤ 2 * sat E W i := by
  by_contra hne
  push_neg at hne
  have hdiff : ∀ i ∈ S, sat E W i + 1 ≤ (E.approves i ∩ (T \ W)).card := by
    intro i hi
    have h1 := hne i hi
    have hsub : E.approves i ∩ T ⊆ (E.approves i ∩ (T \ W)) ∪ (E.approves i ∩ W) := by
      intro c hc
      simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff] at hc ⊢
      by_cases hw : c ∈ W
      · exact Or.inr ⟨hc.1, hw⟩
      · exact Or.inl ⟨hc.1, hc.2, hw⟩
    have := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    unfold sat at h1 ⊢
    omega
  have hT : (T \ W).Nonempty := by
    obtain ⟨i, hi⟩ := hS
    have := hdiff i hi
    rw [Finset.nonempty_iff_ne_empty]
    intro h0
    rw [h0] at this
    simp at this
  have key : (S.card : ℚ) ≤ ∑ c ∈ T \ W, ∑ i ∈ approversIn E Finset.univ c, (1 : ℚ) / (sat E W i + 1) := by
    calc (S.card : ℚ) = ∑ i ∈ S, (1 : ℚ) := by simp
      _ ≤ ∑ i ∈ S, ((E.approves i ∩ (T \ W)).card : ℚ) / (sat E W i + 1) := by
          apply Finset.sum_le_sum
          intro i hi
          have := hdiff i hi
          rw [le_div_iff₀ (by positivity)]
          norm_cast
          omega
      _ = ∑ i ∈ S, ∑ c ∈ T \ W, (if c ∈ E.approves i then (1 : ℚ) / (sat E W i + 1) else 0) := by
          apply Finset.sum_congr rfl
          intro i _
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, Finset.filter_mem_eq_inter,
            Finset.inter_comm]
          ring
      _ ≤ ∑ i, ∑ c ∈ T \ W, (if c ∈ E.approves i then (1 : ℚ) / (sat E W i + 1) else 0) := by
          apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          intro i _ _
          apply Finset.sum_nonneg
          intro c _
          split_ifs <;> positivity
      _ = ∑ c ∈ T \ W, ∑ i ∈ approversIn E Finset.univ c, (1 : ℚ) / (sat E W i + 1) := by
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro c _
          rw [approversIn, Finset.sum_filter]
  have hlt' : ∑ c ∈ T \ W, ∑ i ∈ approversIn E Finset.univ c, (1 : ℚ) / (sat E W i + 1)
      < ∑ c ∈ T \ W, quota E :=
    Finset.sum_lt_sum_of_nonempty hT (fun c hc => h c (Finset.mem_sdiff.mp hc).2)
  rw [Finset.sum_const, nsmul_eq_mul] at hlt'
  have hq : 0 ≤ quota E := by unfold quota; positivity
  have hcd : ((T \ W).card : ℚ) ≤ T.card := by exact_mod_cast Finset.card_le_card Finset.sdiff_subset
  nlinarith


