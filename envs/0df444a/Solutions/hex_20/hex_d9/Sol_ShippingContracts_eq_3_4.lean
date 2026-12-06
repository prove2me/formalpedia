-- Prove2me | solution 1 for ShippingContracts.eq_3_4
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-05T18:54:14.38166+00:00
-- url     : https://prove2.me/submissions/007ae79a-a913-4c99-a050-c93ff7ef3b6c

import Mathlib
import Definitions.hex_2a.hex_6d.Def_ShippingContracts_Model

open MeasureTheory ProbabilityTheory

namespace ShippingContracts.EqThreeFour

/-- The newsvendor cost `G(q) = E[c_o (q − D)⁺ + a (D − q)⁺]`. -/
noncomputable def nvCost (μ : Measure ℝ) (co a q : ℝ) : ℝ :=
  ∫ x, (co * max (q - x) 0 + a * max (x - q) 0) ∂μ

lemma nv_integrable (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hint : Integrable (fun x : ℝ => x) μ) (co a q : ℝ) :
    Integrable (fun x => co * max (q - x) 0 + a * max (x - q) 0) μ := by
  have h1 : Integrable (fun x : ℝ => q - x) μ := (integrable_const q).sub hint
  have h2 : Integrable (fun x : ℝ => x - q) μ := hint.sub (integrable_const q)
  exact (h1.pos_part.const_mul co).add (h2.pos_part.const_mul a)

lemma nv_pointwise (co a q y x : ℝ) (hco : 0 ≤ co) (ha : 0 ≤ a) :
    (y - q) * ((co + a) * (Set.Iic q).indicator (fun _ => (1 : ℝ)) x - a) ≤
      (co * max (y - x) 0 + a * max (x - y) 0) - (co * max (q - x) 0 + a * max (x - q) 0) := by
  by_cases hx : x ≤ q
  · rw [Set.indicator_of_mem (Set.mem_Iic.2 hx), max_eq_left (by linarith : (0:ℝ) ≤ q - x),
      max_eq_right (by linarith : x - q ≤ 0)]
    have h1 : y - x ≤ max (y - x) 0 := le_max_left _ _
    have h2 : (0:ℝ) ≤ max (x - y) 0 := le_max_right _ _
    nlinarith [mul_le_mul_of_nonneg_left h1 hco, mul_nonneg ha h2]
  · rw [not_le] at hx
    rw [Set.indicator_of_notMem (by simpa using hx), max_eq_right (by linarith : q - x ≤ 0),
      max_eq_left (by linarith : (0:ℝ) ≤ x - q)]
    have h1 : x - y ≤ max (x - y) 0 := le_max_left _ _
    have h2 : (0:ℝ) ≤ max (y - x) 0 := le_max_right _ _
    nlinarith [mul_le_mul_of_nonneg_left h1 ha, mul_nonneg hco h2]

/-- Subgradient inequality: `G(y) − G(q) ≥ (y − q)((c_o + a) F(q) − a)`. -/
lemma nv_subgrad (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hint : Integrable (fun x : ℝ => x) μ) (co a : ℝ) (hco : 0 ≤ co) (ha : 0 ≤ a) (q y : ℝ) :
    (y - q) * ((co + a) * cdf μ q - a) ≤ nvCost μ co a y - nvCost μ co a q := by
  unfold nvCost
  rw [← integral_sub (nv_integrable μ hint co a y) (nv_integrable μ hint co a q)]
  have hind : Integrable (fun x => (y - q) * ((co + a) *
      (Set.Iic q).indicator (fun _ => (1 : ℝ)) x - a)) μ :=
    (((integrable_const (1:ℝ)).indicator measurableSet_Iic).const_mul (co + a)
      |>.sub (integrable_const a)).const_mul (y - q)
  have hcalc : ∫ x, (y - q) * ((co + a) *
      (Set.Iic q).indicator (fun _ => (1 : ℝ)) x - a) ∂μ = (y - q) * ((co + a) * cdf μ q - a) := by
    rw [integral_const_mul, integral_sub
      (((integrable_const (1:ℝ)).indicator measurableSet_Iic).const_mul (co + a))
      (integrable_const a), integral_const_mul, integral_indicator_const _ measurableSet_Iic,
      integral_const, cdf_eq_real]
    simp
  rw [← hcalc]
  exact integral_mono hind ((nv_integrable μ hint co a y).sub (nv_integrable μ hint co a q))
    (fun x => nv_pointwise co a q y x hco ha)

lemma cdf_zero (μ : Measure ℝ) [IsProbabilityMeasure μ] (hD : DemandLaw μ) : cdf μ 0 = 0 := by
  have hneg : ∀ x < (0:ℝ), cdf μ x = 0 := by
    intro x hx
    rw [cdf_eq_real]
    have h0 : μ {y : ℝ | ¬ 0 ≤ y} = 0 := ae_iff.1 hD.nonneg
    have : μ (Set.Iic x) = 0 :=
      measure_mono_null (fun y hy => by simp at hy ⊢; linarith) h0
    simp [Measure.real, this]
  have hcl : IsClosed {x : ℝ | cdf μ x = 0} := isClosed_eq hD.continuous_cdf continuous_const
  have hsub : closure (Set.Iio (0:ℝ)) ⊆ {x : ℝ | cdf μ x = 0} :=
    hcl.closure_subset_iff.2 (fun x hx => hneg x hx)
  rw [closure_Iio] at hsub
  exact hsub (Set.mem_Iic.2 le_rfl)

/-- Every `t ∈ [0, 1)` is `F(q)` for some `q ≥ 0`. -/
lemma exists_quantile (μ : Measure ℝ) [IsProbabilityMeasure μ] (hD : DemandLaw μ)
    (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t < 1) : ∃ q : ℝ, 0 ≤ q ∧ cdf μ q = t := by
  obtain ⟨R, hR⟩ := ((tendsto_cdf_atTop μ).eventually (lt_mem_nhds ht1)).exists_forall_of_atTop
  set R' := max R 0
  have hR' : t < cdf μ R' := hR R' (le_max_left _ _)
  have hmem : t ∈ Set.Icc (cdf μ 0) (cdf μ R') := by
    rw [cdf_zero μ hD]; exact ⟨ht0, hR'.le⟩
  obtain ⟨q, hq, hqt⟩ := intermediate_value_Icc (le_max_right R 0)
    hD.continuous_cdf.continuousOn hmem
  exact ⟨q, hq.1, hqt⟩

/-- Newsvendor comparison: with `c_o > 0`, `a ≥ 0` and `F(q*) = a/(a + c_o)`, `q* ≥ 0`,
`q*` minimizes `G`, and strictly so against every `q ≥ 0` with `F(q) ≠ F(q*)`. -/
lemma nv_argmin (μ : Measure ℝ) [IsProbabilityMeasure μ] (hD : DemandLaw μ)
    (co a : ℝ) (hco : 0 < co) (ha : 0 ≤ a) (qs : ℝ) (hqs0 : 0 ≤ qs)
    (hqs : cdf μ qs = a / (a + co)) :
    (∀ y, nvCost μ co a qs ≤ nvCost μ co a y) ∧
    (∀ q, 0 ≤ q → cdf μ q ≠ a / (a + co) → nvCost μ co a qs < nvCost μ co a q) := by
  have hpos : 0 < a + co := by linarith
  have hh : (co + a) * cdf μ qs - a = 0 := by
    rw [hqs]; field_simp; ring
  have ht1 : a / (a + co) < 1 := by rw [div_lt_one hpos]; linarith
  have sg := nv_subgrad μ hD.integrable co a hco.le ha
  refine ⟨fun y => by have := sg qs y; rw [hh, mul_zero] at this; linarith, ?_⟩
  intro q hq0 hne
  set m := (q + qs) / 2
  have hm0 : 0 ≤ m := by positivity
  have h2 := sg qs m
  rw [hh, mul_zero] at h2
  have h3 := sg m q
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · -- `F(q) < t`, so `q < q*` and `F(m) < t`
    have hqlt : q < qs := by
      by_contra h; rw [not_lt] at h
      have := monotone_cdf μ h; linarith
    have hFm : cdf μ m < cdf μ qs := by
      have hle : cdf μ m ≤ cdf μ qs := monotone_cdf μ (by simp only [m]; linarith)
      exact hD.strictMonoOn_cdf ⟨hm0, by linarith⟩ ⟨hqs0, by linarith⟩
        (by simp only [m]; linarith)
    have : 0 < (q - m) * ((co + a) * cdf μ m - a) := by
      apply mul_pos_of_neg_of_neg
      · simp only [m]; linarith
      · have : (co + a) * cdf μ m < (co + a) * cdf μ qs :=
          mul_lt_mul_of_pos_left hFm (by linarith)
        linarith
    linarith
  · have hqgt : qs < q := by
      by_contra h; rw [not_lt] at h
      have := monotone_cdf μ h; linarith
    have hFm : cdf μ qs < cdf μ m := by
      by_cases h1 : cdf μ m < 1
      · exact hD.strictMonoOn_cdf ⟨hqs0, by linarith⟩ ⟨hm0, h1⟩ (by simp only [m]; linarith)
      · rw [not_lt] at h1; linarith
    have : 0 < (q - m) * ((co + a) * cdf μ m - a) := by
      apply mul_pos
      · simp only [m]; linarith
      · have : (co + a) * cdf μ qs < (co + a) * cdf μ m :=
          mul_lt_mul_of_pos_left hFm (by linarith)
        linarith
    linarith

lemma sellerProfit_flat (P : Params) (μ : Measure ℝ) (ν r q : ℝ) :
    sellerProfit P μ ⟨ν, 0, 0⟩ r q =
      (∫ x, x ∂μ) * (P.p - P.cProc - ν) - nvCost μ P.co (P.cu - ν) q := by
  simp [sellerProfit, nvCost]

end ShippingContracts.EqThreeFour

open ShippingContracts ShippingContracts.EqThreeFour in
theorem solution (P : Params) (hPr : P.Prices)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (hD : DemandLaw μ) (ν : ℝ) (hν : ν ≤ P.cu) :
    (∃ q : ℝ, 0 ≤ q ∧ cdf μ q = (P.cu - ν) / ((P.cu - ν) + P.co)) ∧
    ∀ r q : ℝ, SellerBR P μ ⟨ν, 0, 0⟩ r q ↔
      (0 ≤ r ∧ 0 ≤ q ∧ cdf μ q = (P.cu - ν) / ((P.cu - ν) + P.co)) := by
  have hco : 0 < P.co := by have := hPr.s_lt_cProc; unfold Params.co; linarith
  have ha : 0 ≤ P.cu - ν := by linarith
  have hpos : 0 < (P.cu - ν) + P.co := by linarith
  have hex : ∃ q : ℝ, 0 ≤ q ∧ cdf μ q = (P.cu - ν) / ((P.cu - ν) + P.co) :=
    exists_quantile μ hD _ (div_nonneg ha hpos.le) (by rw [div_lt_one hpos]; linarith)
  refine ⟨hex, fun r q => ⟨fun h => ⟨h.1, h.2.1, ?_⟩, fun h => ⟨h.1, h.2.1, ?_⟩⟩⟩
  · obtain ⟨qs, hqs0, hqs⟩ := hex
    by_contra hne
    have hlt := (nv_argmin μ hD P.co (P.cu - ν) hco ha qs hqs0 hqs).2 q h.2.1 hne
    have := h.2.2 r qs h.1 hqs0
    rw [sellerProfit_flat, sellerProfit_flat] at this
    linarith
  · intro r' q' _ _
    have := (nv_argmin μ hD P.co (P.cu - ν) hco ha q h.2.1 h.2.2).1 q'
    rw [sellerProfit_flat, sellerProfit_flat]
    linarith
