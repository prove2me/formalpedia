-- Prove2me | solution 1 for RetailerLedMarketplaces.CapacityAllocation.seller_entry
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T06:02:52.223815+00:00
-- url     : https://prove2.me/submissions/d85c5fe6-04f4-468f-9386-b8ab17dcc809

import Theorems.hex_86.hex_e2.Thm_RetailerLedMarketplaces_CapacityAllocation_pricing_continuation

open MeasureTheory Set RetailerMarketplace.Entry
noncomputable section
attribute [local instance] Classical.propDecidable

open RetailerLedMarketplaces.CapacityAllocation in
theorem solution (p : Parameters) :
    MeasurableSet (sellerEntry p) ∧ sellerEntry p ⊆ Ici p.c ∧
    (p.f < 1 → sellerEntry p = Ici (sellerThresholdReal p)) ∧
    (p.f = 1 → sellerEntry p = ∅ ∧ sellerThreshold p = ⊤) ∧
    (∀ v ∈ Ici p.c, PricingReport p v) ∧
    (∀ v ∈ sellerEntry p, ∀ m : Bool, 0 ≤ outcomeT p v m true) ∧
    (∀ v ∈ Ici p.c, v ∉ sellerEntry p → ∀ m : Bool, outcomeT p v m true = 0) ∧
    ∀ plan : Set ℝ → Set ℝ, SellerStable p (sellerEntry p) (plan (sellerEntry p)) plan := by
  have hrep := RetailerLedMarketplaces.CapacityAllocation.pricing_continuation p
  have c0 : 0 ≤ p.c := p.cost_nonneg
  have f0 : 0 ≤ p.f := p.fee_range.1
  have f1 : p.f ≤ 1 := p.fee_range.2
  have hsub : sellerEntry p ⊆ Ici p.c := by
    intro v hv
    unfold sellerEntry at hv
    split_ifs at hv with h
    · exact absurd hv (notMem_empty v)
    · exact hv.1
  -- membership characterization
  have hmem : ∀ v, v ∈ sellerEntry p ↔ p.f ≠ 1 ∧ p.c ≤ v ∧ Viable p v := by
    intro v
    unfold sellerEntry
    split_ifs with h <;> simp [h]
  -- zero payoff of T off the entry set
  have hzero : ∀ v ∈ Ici p.c, v ∉ sellerEntry p → ∀ m : Bool, outcomeT p v m true = 0 := by
    intro v hv hn m
    have hv' : p.c ≤ v := hv
    rw [hmem] at hn
    by_cases hV : Viable p v
    · have hf : p.f = 1 := by
        by_contra hf; exact hn ⟨hf, hv', hV⟩
      have hV' : p.c ≤ (1 - p.f) * v := hV
      rw [hf] at hV'
      have hc : p.c = 0 := by linarith
      obtain ⟨-, -, -, -, h4, -, -⟩ := hrep v hv
      obtain ⟨-, -, -, -, h5, -, -, -, h8, -, -, -⟩ := h4 hV
      cases m
      · rw [h5, piSBT_T, hf, hc]; ring
      · rw [h8, hf, hc]; ring
    · obtain ⟨-, -, -, -, -, h5, -⟩ := hrep v hv
      obtain ⟨-, -, h3, h4, -, -⟩ := h5 hV
      cases m
      · exact h3
      · exact h4
  refine ⟨?_, hsub, ?_, ?_, hrep, ?_, hzero, ?_⟩
  · unfold sellerEntry
    split_ifs
    · exact MeasurableSet.empty
    · exact (measurableSet_Ici).inter
        (measurableSet_le measurable_const (measurable_const.mul measurable_id))
  · intro hf
    have hpos : 0 < 1 - p.f := by linarith
    ext v
    rw [hmem]
    simp only [mem_Ici, sellerThresholdReal, vT, Viable]
    rw [div_le_iff₀ hpos]
    constructor
    · rintro ⟨-, -, h⟩; linarith
    · intro h
      refine ⟨hf.ne, ?_, by linarith⟩
      nlinarith
  · intro hf
    refine ⟨by simp [sellerEntry, hf], by simp [sellerThreshold, hf]⟩
  · intro v hv m
    have hv' := hsub hv
    exact ((hrep v hv').2.2.2.2.2.2 m true).2
  · intro plan v hv
    by_cases he : v ∈ sellerEntry p
    · simp only [he, decide_true, Bool.not_true]
      have := ((hrep v hv).2.2.2.2.2.2 (decide (v ∈ plan (sellerEntry p))) true).2
      simpa [outcomeT] using this
    · simp only [he, decide_false, Bool.not_false]
      rw [hzero v hv he]
      simp [outcomeT]
