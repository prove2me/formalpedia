-- Prove2me | solution 1 for MaxSpectralRisk.Duality.Supplement.lemma_7
-- status  : ACCEPTED   (prove)
-- author  : @mikedeng1
-- created : 2026-11-27T07:18:06.026117+00:00
-- url     : https://prove2.me/submissions/0a2563ad-1bc6-4675-9afc-0d53f2cf2c38

import Mathlib


open MeasureTheory

/-- Lemma 7, pp. 16–17. The whole (δ + sqrt(...)) is divided by 2.
The shift is nonnegative, as stipulated before the source's existence claim. -/
theorem solution {W : Type*} [TopologicalSpace W] [PolishSpace W]
    [MeasurableSpace W] [BorelSpace W]
    (m : ProbabilityMeasure W) (A c : ℝ) (f : W → ℝ)
    (hA : 1 < A) (hf : MemLp f ⊤ (m : Measure W))
    (hbound : ∀ᵐ w ∂(m : Measure W), 0 ≤ f w ∧ f w ≤ A)
    (hc : 0 < c ∧ c < 1) (hint : ∫ w, f w ∂(m : Measure W) = c)
    (hdisc : 0 < (A - 1) ^ 2 - 4 * c * (1 - c)) :
    ∃ r : ℝ, 0 ≤ r ∧
      r ≤ A - c - ((A - 1) + Real.sqrt ((A - 1) ^ 2 - 4 * c * (1 - c))) / 2 ∧
      (∫ w, min A (f w + r) ∂(m : Measure W)) = 1 := by
        obtain ⟨hc0, hc1⟩ := hc
        set D := (A - 1) ^ 2 - 4 * c * (1 - c) with hD
        set s := Real.sqrt D with hs
        have hs0 : 0 ≤ s := Real.sqrt_nonneg _
        have hss : s ^ 2 = D := Real.sq_sqrt hdisc.le
        set R := A - c - ((A - 1) + s) / 2 with hR
        have hsA : s < A - 1 := by
          have : s ^ 2 < (A - 1) ^ 2 := by rw [hss]; nlinarith
          nlinarith
        have hR1 : 1 - c < R := by rw [hR]; linarith
        have hR0 : 0 ≤ R := by linarith
        have hRA : R ≤ A := by rw [hR]; linarith
        have hquad : R ^ 2 - (A - 2 * c + 1) * R + A * (1 - c) = 0 := by
          rw [hR]; nlinarith [hss]
        have hkey : A * (1 - c) ≤ R * (A - c) := by nlinarith
        set μ := (m : Measure W) with hμ
        have hfi : Integrable f μ := hf.integrable le_top
        have hgi : ∀ r : ℝ, Integrable (fun w => min A (f w + r)) μ := by
          intro r
          have := (integrable_const A).inf (hfi.add (integrable_const r))
          exact this
        have hcont : ContinuousOn (fun r => ∫ w, min A (f w + r) ∂μ) (Set.Icc 0 R) := by
          apply continuousOn_of_dominated (bound := fun w => A + |f w| + R)
          · intro r _; exact (hgi r).aestronglyMeasurable
          · intro r hr
            filter_upwards with w
            rw [Real.norm_eq_abs, abs_le]
            obtain ⟨h1, h2⟩ := hr
            constructor
            · have := neg_abs_le (f w)
              rcases le_total A (f w + r) with h | h
              · rw [min_eq_left h]; linarith [abs_nonneg (f w)]
              · rw [min_eq_right h]; linarith
            · have := min_le_left A (f w + r); linarith [abs_nonneg (f w)]
          · exact ((integrable_const A).add hfi.abs).add (integrable_const R)
          · filter_upwards with w
            exact (continuous_const.min (continuous_const.add continuous_id)).continuousOn
        have hg0 : (∫ w, min A (f w + 0) ∂μ) = c := by
          rw [← hint]
          apply integral_congr_ae
          filter_upwards [hbound] with w hw
          simp [min_eq_right hw.2]
        have hgR : 1 ≤ ∫ w, min A (f w + R) ∂μ := by
          have hle : (fun w => R + f w * ((A - R) / A)) ≤ᵐ[μ] fun w => min A (f w + R) := by
            filter_upwards [hbound] with w hw
            obtain ⟨h1, h2⟩ := hw
            have hA0 : 0 < A := by linarith
            have hq : f w * ((A - R) / A) ≤ f w := by
              have : (A - R) / A ≤ 1 := by rw [div_le_one hA0]; linarith
              have : 0 ≤ (A - R) / A := div_nonneg (by linarith) hA0.le
              nlinarith
            have hq2 : f w * ((A - R) / A) ≤ A - R := by
              rw [mul_div_assoc']
              rw [div_le_iff₀ hA0]; nlinarith
            exact le_min (by linarith) (by linarith)
          have h : ∫ w, (R + f w * ((A - R) / A)) ∂μ ≤ ∫ w, min A (f w + R) ∂μ :=
            integral_mono_ae ((integrable_const R).add (hfi.mul_const _)) (hgi R) hle
          rw [integral_add (integrable_const R) (hfi.mul_const _), integral_mul_const, hint] at h
          simp at h
          have hA0 : 0 < A := by linarith
          have : 1 ≤ R + c * ((A - R) / A) := by
            rw [mul_div_assoc', ← sub_nonneg]
            have : R + c * (A - R) / A - 1 = (R * (A - c) - A * (1 - c)) / A := by
              field_simp; ring
            rw [this]; apply div_nonneg <;> linarith
          linarith
        have hmem : (1 : ℝ) ∈ Set.Icc (∫ w, min A (f w + 0) ∂μ) (∫ w, min A (f w + R) ∂μ) :=
          ⟨by rw [hg0]; linarith, hgR⟩
        obtain ⟨r, ⟨hr0, hrR⟩, hr⟩ := intermediate_value_Icc hR0 hcont hmem
        exact ⟨r, hr0, hrR, hr⟩
