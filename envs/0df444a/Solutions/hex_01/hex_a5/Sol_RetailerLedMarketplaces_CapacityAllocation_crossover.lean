-- Prove2me | solution 1 for RetailerLedMarketplaces.CapacityAllocation.crossover
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T06:14:07.449027+00:00
-- url     : https://prove2.me/submissions/d60da8a9-2cea-4418-ab18-411332f9fe10

import Theorems.hex_68.hex_ec.Thm_RetailerLedMarketplaces_CapacityAllocation_marginal_profit
import Theorems.hex_df.hex_a6.Thm_RetailerLedMarketplaces_CapacityAllocation_cdf_quantile

open MeasureTheory Set RetailerMarketplace.Entry
noncomputable section

open RetailerLedMarketplaces.CapacityAllocation in
theorem solution (p : Parameters) (hsteer : 1 / 2 ≤ p.lam) (hfee : p.f < 1)
    (d : ProductLaw p.c) :
    crossoverReal p = p.c * p.lam / ((1 - p.f) ^ 2 * (p.lam - p.f * (1 - p.lam))) ∧
    p.c ≤ sellerThresholdReal p ∧ sellerThresholdReal p ≤ crossoverReal p ∧
    entryGain p (crossoverReal p) = piSBM p.c (sellerThresholdReal p) ∧
    (sellerThresholdReal p < crossoverReal p ↔ 0 < p.c ∧ 0 < p.f) ∧
    (∀ v u : ℝ, crossoverReal p ≤ v → u ∈ Ico p.c (sellerThresholdReal p) →
      piSBM p.c u < entryGain p v) ∧
    (p.f = 0 → crossoverReal p = p.c ∧ sellerThresholdReal p = p.c) ∧
    (p.c = 0 → crossoverReal p = 0 ∧ sellerThresholdReal p = 0) ∧
    capacityThreshold p d = 1 - cdf d (crossoverReal p) ∧
    capacityThreshold p d ∈ Icc 0 1 ∧
    d.measure (Ici (crossoverReal p)) = ENNReal.ofReal (capacityThreshold p d) ∧
    (p.f = 0 ∨ p.c = 0 → capacityThreshold p d = 1) ∧
    capacityQuantile p d 0 = ⊤ ∧ capacityQuantile p d 1 = (p.c : EReal) ∧
    ∀ k ∈ Icc (0 : ℝ) 1,
      d.measure (upperTail p (capacityQuantile p d k)) = ENNReal.ofReal k ∧
      (0 < k → ∃ q : ℝ, capacityQuantile p d k = (q : EReal) ∧ p.c ≤ q ∧
        cdf d q = 1 - k) := by
  have l1 : p.lam ≤ 1 := p.steering_range.2
  have f0 : 0 ≤ p.f := p.fee_range.1
  have c0 : 0 ≤ p.c := p.cost_nonneg
  have h1f : 0 < 1 - p.f := by linarith
  obtain ⟨hD, hN, hform, hzero, hpos, hmono, -, -, -⟩ :=
    RetailerLedMarketplaces.CapacityAllocation.marginal_profit p hsteer hfee
  obtain ⟨-, -, -, hbnd, hbelow, hIci, -, hq⟩ :=
    RetailerLedMarketplaces.CapacityAllocation.cdf_quantile p d
  set D := 1 - p.f * (1 - p.lam) with hDdef
  set N := p.lam - p.f * (1 - p.lam) with hNdef
  have hvT : sellerThresholdReal p = p.c / (1 - p.f) := rfl
  have hvS : crossoverReal p = p.c * p.lam / ((1 - p.f) ^ 2 * N) := rfl
  have h1f' : (1 - p.f) ≠ 0 := h1f.ne'
  have hN' : N ≠ 0 := hN.ne'
  have hD' : D ≠ 0 := hD.ne'
  have hdiff : crossoverReal p - sellerThresholdReal p = p.c * p.f * D / ((1 - p.f) ^ 2 * N) := by
    rw [hvS, hvT]
    field_simp
    rw [hNdef, hDdef]
    ring
  have hden : 0 < (1 - p.f) ^ 2 * N := by positivity
  have hdiff_nn : 0 ≤ crossoverReal p - sellerThresholdReal p := by
    rw [hdiff]; positivity
  have hcvT : p.c ≤ sellerThresholdReal p := by
    rw [hvT, le_div_iff₀ h1f]; nlinarith
  have hvTvS : sellerThresholdReal p ≤ crossoverReal p := by linarith
  have hlin : ∀ v ∈ Ici (sellerThresholdReal p),
      entryGain p v = (v - sellerThresholdReal p) * ((1 - p.f) * N / D) := by
    intro v hv
    rw [(hform v hv).1, marginalFormula, hvT, mul_div_assoc]
  have hcross : entryGain p (crossoverReal p) = piSBM p.c (sellerThresholdReal p) := by
    rw [hlin _ hvTvS, hdiff, piSBM, hvT]
    field_simp
    ring
  have hf1 : p.f ≠ 1 := hfee.ne
  have hkb : capacityThreshold p d = 1 - cdf d (crossoverReal p) := by
    unfold capacityThreshold; rw [if_neg hf1]
  have hvS0 : p.f = 0 ∨ p.c = 0 → crossoverReal p = p.c := by
    rintro (h | h)
    · rw [hvS, hNdef, h]
      have : p.lam ≠ 0 := by linarith
      simp only [zero_mul, sub_zero, one_pow, one_mul]
      exact mul_div_cancel_right₀ _ this
    · rw [hvS, h]; simp
  refine ⟨rfl, hcvT, hvTvS, hcross, ?_, ?_, ?_, ?_, hkb, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · constructor
    · intro h
      have h2 : 0 < p.c * p.f * D / ((1 - p.f) ^ 2 * N) := by rw [← hdiff]; linarith
      have h3 : 0 < p.c * p.f * D := by
        by_contra hc; push Not at hc
        have := div_nonpos_of_nonpos_of_nonneg hc hden.le
        linarith
      have h4 : 0 < p.c * p.f := by
        by_contra hc; push Not at hc
        nlinarith
      constructor
      · by_contra hc; push Not at hc
        have : p.c = 0 := le_antisymm hc c0
        rw [this] at h4; simp at h4
      · by_contra hc; push Not at hc
        have : p.f = 0 := le_antisymm hc f0
        rw [this] at h4; simp at h4
    · rintro ⟨hc, hf⟩
      have : 0 < p.c * p.f * D / ((1 - p.f) ^ 2 * N) := by positivity
      linarith
  · intro v u hv hu
    have hu' : u - p.c < sellerThresholdReal p - p.c := by linarith [hu.2]
    have hvT' : sellerThresholdReal p ≤ v := le_trans hvTvS hv
    have : entryGain p (crossoverReal p) ≤ entryGain p v :=
      hmono.monotoneOn hvTvS hvT' hv
    rw [hcross, piSBM] at this
    rw [piSBM]
    linarith
  · intro h
    refine ⟨hvS0 (Or.inl h), ?_⟩
    rw [hvT, h]; simp
  · intro h
    refine ⟨by rw [hvS0 (Or.inr h), h], ?_⟩
    rw [hvT, h]; simp
  · rw [hkb]
    obtain ⟨h0, h1⟩ := hbnd (crossoverReal p)
    constructor <;> linarith
  · rw [hIci, hkb]
  · intro h
    rw [hkb, hvS0 h, hbelow p.c le_rfl]; ring
  · exact ((hq 0 ⟨le_refl _, zero_le_one⟩).2.1 rfl).1
  · exact (hq 1 ⟨zero_le_one, le_refl _⟩).2.2.1 rfl
  · intro k hk
    obtain ⟨h1, -, -, h4, -⟩ := hq k hk
    refine ⟨h1, fun hk0 => ?_⟩
    obtain ⟨q, hQ, hcq, hGq, -⟩ := h4 hk0
    exact ⟨q, hQ, hcq, hGq⟩
