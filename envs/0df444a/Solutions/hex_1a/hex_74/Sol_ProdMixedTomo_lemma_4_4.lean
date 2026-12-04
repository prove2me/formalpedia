-- Prove2me | solution 1 for ProdMixedTomo.lemma_4_4
-- status  : ACCEPTED   (prove)
-- author  : @patunz
-- created : 2026-12-04T05:25:45.884557+00:00
-- url     : https://prove2.me/submissions/780cbe7c-7f07-43e2-8abc-278f194cd269

import Mathlib
import Definitions.hex_90.hex_06.Def_ProdMixedTomo_Weights

open ProdMixedTomo

theorem solution (N : ℕ) (τ w : Fin N → ℝ) (A B : Finset (Fin N)) (τmax : ℝ)
    (hτ0 : τ ≠ 0) (hτ : ∀ i, 0 ≤ τ i) (hw : w ∈ Gamma N) (hAB : Disjoint A B)
    (hcover : A ∪ B = Finset.univ)
    (hscore : ∑ i ∈ A, w i * τ i ≤ ∑ i ∈ B, w i * τ i)
    (hmax_mem : ∃ i, 0 < w i ∧ τ i = τmax) (hmax_ge : ∀ i, 0 < w i → τ i ≤ τmax)
    (hpos : 0 < τmax) :
    nnz (fun i => (1 - τ i / τmax) * w i) < nnz w ∧
      ∑ i ∈ A, (w i - (1 - τ i / τmax) * w i) ≤ ∑ i ∈ B, (w i - (1 - τ i / τmax) * w i) := by
  constructor
  · obtain ⟨i0, hw0, hτ0'⟩ := hmax_mem
    unfold nnz
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff_of_subset]
    · refine ⟨i0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw0.ne'⟩, ?_⟩
      intro h
      apply (Finset.mem_filter.mp h).2
      show (1 - τ i0 / τmax) * w i0 = 0
      rw [hτ0', div_self hpos.ne', sub_self, zero_mul]
    · intro i hi
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      intro h0
      apply (Finset.mem_filter.mp hi).2
      show (1 - τ i / τmax) * w i = 0
      rw [h0, mul_zero]
  · have e : ∀ (S : Finset (Fin N)), ∑ i ∈ S, (w i - (1 - τ i / τmax) * w i) =
        (∑ i ∈ S, w i * τ i) / τmax := by
      intro S
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro i _
      field_simp
      ring
    rw [e A, e B]
    exact div_le_div_of_nonneg_right hscore hpos.le
