-- Prove2me | solution 1 for primeGaps168_six_zero_cells
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-19T13:14:44.968405+00:00
-- url     : https://prove2.me/submissions/bf067d04-b616-4e6c-9824-ff1dcc9efa74

import Mathlib
open MeasureTheory Finset

/- Six zero-price cells of Xinrui Li's PrimeGaps168.
   The equal partition extends the three-element subset argument in
   Target168GateAuditReceipt.no_six to both relevant dimensions. -/
theorem solution (m : ℕ) (a : ℝ)
    (hcell : (m = 3 ∧ a ∈ ({0.42045, 0.42184, 0.42326, 0.42448, 0.42665} : Set ℝ)) ∨
             (m = 4 ∧ a = 0.44062))
    {X : Type} [MeasurableSpace X] (μ : Measure X)
    (t : X → Fin (m + m) → ℝ) (f : X → ℝ)
    (hs : ∀ x, f x ≠ 0 →
      (∑ i, t x i) = 1 ∧ (∀ i, 1 - 2*a ≤ t x i) ∧
      ∀ D : Finset (Fin (m + m)), (∑ i ∈ D, t x i) < a ∨
        1 - a < ∑ i ∈ D, t x i) :
    f = 0 ∧ (∫ x, f x ∂μ) = 0 := by
  have hcut : a ≤ (m : ℝ) * (1 - 2*a) := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hcell
    rcases hcell with ⟨rfl, h⟩ | ⟨rfl, rfl⟩
    · rcases h with rfl | rfl | rfl | rfl | rfl <;> norm_num
    · norm_num
  have hcard : m ≤ (univ : Finset (Fin (m + m))).card := by simp
  obtain ⟨D, _, hd⟩ := Finset.exists_subset_card_eq hcard
  have hc : Dᶜ.card = m := by rw [card_compl, Fintype.card_fin, hd]; omega
  have hz : f = 0 := by
    funext x
    change f x = 0
    by_contra hn
    obtain ⟨ht, hl, hg⟩ := hs x hn
    have lower (S : Finset (Fin (m + m))) (h : S.card = m) :
        a ≤ ∑ i ∈ S, t x i := by
      calc
        a ≤ (m : ℝ) * (1 - 2*a) := hcut
        _ = ∑ _i ∈ S, (1 - 2*a) := by rw [sum_const, h, nsmul_eq_mul]
        _ ≤ _ := sum_le_sum fun i _ => hl i
    have hsum := (sum_add_sum_compl D (t x)).trans ht
    rcases hg D with h | h
    · exact (lower D hd).not_gt h
    · linarith [lower Dᶜ hc]
  exact ⟨hz, by simp [hz]⟩
