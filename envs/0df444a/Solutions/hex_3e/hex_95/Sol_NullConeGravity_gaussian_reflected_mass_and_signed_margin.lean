-- Prove2me | solution 1 for NullConeGravity.gaussian_reflected_mass_and_signed_margin
-- status  : ACCEPTED   (prove)
-- author  : @scuba8684
-- created : 2026-11-30T00:55:48.949768+00:00
-- url     : https://prove2.me/submissions/9ec27e09-7091-4d2a-92d8-caae0c991b8d

import Mathlib

open scoped BigOperators

section
variable {ι : Type*}

private noncomputable def normSq (modes : Finset ι) (a : ι → ℝ) : ℝ :=
  ∏ i ∈ modes, (1 - a i)⁻¹

private theorem log_one_sub_bounds {a q : ℝ} (ha : 0 ≤ a) (haq : a ≤ q) (hq : q < 1) :
    a ≤ -Real.log (1 - a) ∧ -Real.log (1 - a) ≤ a / (1 - q) := by
  have gap : 0 < 1 - a := sub_pos.mpr (haq.trans_lt hq)
  constructor
  · linarith [Real.log_le_sub_one_of_pos gap]
  · calc
      -Real.log (1 - a) = Real.log ((1 - a)⁻¹) := (Real.log_inv _).symm
      _ ≤ (1 - a)⁻¹ - 1 := Real.log_le_sub_one_of_pos (inv_pos.mpr gap)
      _ = a / (1 - a) := by
        field_simp
        ring
      _ ≤ a / (1 - q) := div_le_div_of_nonneg_left ha (sub_pos.mpr hq) (by linarith)

private theorem normSq_pos (modes : Finset ι) (a : ι → ℝ) (ha : ∀ i ∈ modes, a i < 1) :
    0 < normSq modes a :=
  Finset.prod_pos fun i hi => inv_pos.mpr (sub_pos.mpr (ha i hi))

private theorem one_le_factor {a : ℝ} (ha : 0 ≤ a) (hlt : a < 1) :
    1 ≤ (1 - a)⁻¹ := by
  rw [← one_div]
  exact (le_div_iff₀ (sub_pos.mpr hlt)).mpr (by linarith)

private theorem log_normSq_bounds (modes : Finset ι) (a : ι → ℝ) {q : ℝ}
    (ha : ∀ i ∈ modes, 0 ≤ a i ∧ a i ≤ q) (hq : q < 1) :
    (∑ i ∈ modes, a i) ≤ Real.log (normSq modes a) ∧
    Real.log (normSq modes a) ≤ (∑ i ∈ modes, a i) / (1 - q) := by
  unfold normSq
  rw [Real.log_prod (fun i hi => inv_ne_zero (sub_pos.mpr ((ha i hi).2.trans_lt hq)).ne')]
  simp only [Real.log_inv]
  constructor
  · exact Finset.sum_le_sum fun i hi => (log_one_sub_bounds (ha i hi).1 (ha i hi).2 hq).1
  · rw [Finset.sum_div]
    exact Finset.sum_le_sum fun i hi => (log_one_sub_bounds (ha i hi).1 (ha i hi).2 hq).2

private theorem normSq_le_exp (modes : Finset ι) (a : ι → ℝ) {q budget : ℝ}
    (ha : ∀ i ∈ modes, 0 ≤ a i ∧ a i ≤ q) (hq : q < 1)
    (ht : (∑ i ∈ modes, a i) ≤ budget) :
    normSq modes a ≤ Real.exp (budget / (1 - q)) := by
  have h := (log_normSq_bounds modes a ha hq).2.trans
    (div_le_div_of_nonneg_right ht (sub_nonneg.mpr hq.le))
  simpa only [Real.exp_log (normSq_pos modes a (fun i hi => (ha i hi).2.trans_lt hq))]
    using Real.exp_le_exp.mpr h

/-- A single near-unit singular direction obstructs an absolute mass bound. -/
private theorem factor_le_normSq (modes : Finset ι) (a : ι → ℝ)
    (ha : ∀ i ∈ modes, 0 ≤ a i ∧ a i < 1) {i : ι} (hi : i ∈ modes) :
    (1 - a i)⁻¹ ≤ normSq modes a := by
  classical
  calc
    (1 - a i)⁻¹ = ∏ j ∈ ({i} : Finset ι), (1 - a j)⁻¹ := by simp
    _ ≤ normSq modes a := by
      unfold normSq
      exact Finset.prod_le_prod_of_subset_of_one_le (Finset.singleton_subset_iff.mpr hi)
        (fun j hj => by simpa [Finset.mem_singleton.mp hj] using
          (inv_pos.mpr (sub_pos.mpr (ha i hi).2)).le)
        (fun j hj _ => one_le_factor (ha j hj).1 (ha j hj).2)

private theorem gap_of_normSq_bound (modes : Finset ι) (a : ι → ℝ) {B : ℝ}
    (ha : ∀ i ∈ modes, 0 ≤ a i ∧ a i < 1) (hB : 0 < B)
    (hbound : normSq modes a ≤ B) {i : ι} (hi : i ∈ modes) :
    a i ≤ 1 - B⁻¹ := by
  have hfactor := (factor_le_normSq modes a ha hi).trans hbound
  rw [← one_div] at hfactor
  have hone := (div_le_iff₀ (sub_pos.mpr (ha i hi).2)).mp hfactor
  have hgap : 1 / B ≤ 1 - a i := (div_le_iff₀ hB).mpr (by simpa [mul_comm] using hone)
  rw [one_div] at hgap
  linarith

end

private theorem finite_positive_signed_lower {normalization m response vacuum error : ℝ}
    (hm : 0 < m) (hZ : m ≤ normalization) (hgap : error < vacuum / 2)
    (hlower : vacuum - error ≤ response) :
    0 < m * (vacuum / 2 - error) ∧
    m * (vacuum / 2 - error) ≤ normalization * (response - vacuum / 2) := by
  have hmargin : 0 < vacuum / 2 - error := sub_pos.mpr hgap
  exact ⟨mul_pos hm hmargin,
    mul_le_mul hZ (by linarith) hmargin.le (hm.le.trans hZ)⟩

theorem solution {ι : Type*} (modes : Finset ι) (a : ι → ℝ)
    (q budget openWeight response vacuum error : ℝ)
    (aBounds : ∀ i ∈ modes, 0 ≤ a i ∧ a i ≤ q) (gap : q < 1)
    (summabilityBudget : (∑ i ∈ modes, a i) ≤ budget) (weightPositive : 0 < openWeight)
    (signedMargin : error < vacuum / 2) (responseLower : vacuum - error ≤ response) :
    let normalizedMass := ∏ i ∈ modes, (1 - a i)⁻¹
    let uncutMass := openWeight * normalizedMass
    let signedAmplitude := uncutMass * (response - vacuum / 2)
    openWeight ≤ uncutMass ∧
      uncutMass ≤ openWeight * Real.exp (budget / (1 - q)) ∧
      (∀ B : ℝ, 0 < B → normalizedMass ≤ B →
        (∑ i ∈ modes, a i) ≤ Real.log B ∧
        ∀ i ∈ modes, a i ≤ 1 - B⁻¹) ∧
      0 < openWeight * (vacuum / 2 - error) ∧
        openWeight * (vacuum / 2 - error) ≤ signedAmplitude := by
  intro normalizedMass uncutMass signedAmplitude
  have strictBounds (i : ι) (hi : i ∈ modes) : 0 ≤ a i ∧ a i < 1 :=
    ⟨(aBounds i hi).1, (aBounds i hi).2.trans_lt gap⟩
  have massLower : 1 ≤ normalizedMass := by
    exact Finset.one_le_prod fun i hi => one_le_factor (strictBounds i hi).1 (strictBounds i hi).2
  have weightLower : openWeight ≤ uncutMass := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left massLower weightPositive.le
  have massBudget : normalizedMass ≤ Real.exp (budget / (1 - q)) :=
    normSq_le_exp modes a aBounds gap summabilityBudget
  have hsign := finite_positive_signed_lower weightPositive weightLower signedMargin responseLower
  refine ⟨weightLower, mul_le_mul_of_nonneg_left massBudget weightPositive.le,
    ?_, hsign.1, hsign.2⟩
  intro B hB massBound
  have positiveMass : 0 < normalizedMass := lt_of_lt_of_le zero_lt_one massLower
  refine ⟨(log_normSq_bounds modes a aBounds gap).1.trans (Real.log_le_log positiveMass massBound), ?_⟩
  intro i hi
  exact gap_of_normSq_bound modes a strictBounds hB massBound hi
