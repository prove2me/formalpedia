-- Prove2me | solution 1 for GaussRepeaterNoGo.forward_record_overlap
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-14T07:23:05.520634+00:00
-- url     : https://prove2.me/submissions/124f8da7-23ca-4d7e-9fc8-c79f8028a163

import Mathlib

open MeasureTheory

namespace GaussRepeaterNoGo

/-- Removing the positive part of a postselected encoder loses at most √(2ε) in normalized Bell overlap. -/
theorem forwardFilter_overlap {I E : Type} [Fintype I] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a : I → E) (h : I → ℝ) (ε : ℝ) (hε : 0 ≤ ε)
    (ha : ∀ i, ‖a i‖ ≤ 1) (hh : ∀ i, 0 ≤ h i)
    (hNorm : ∑ i, h i ^ 2 = (Fintype.card I : ℝ))
    (hOverlap : (1 - ε) * (Fintype.card I : ℝ) ≤ ‖∑ i, h i • a i‖) :
    (1 - ε - Real.sqrt (2 * ε)) * (Fintype.card I : ℝ) ≤ ‖∑ i, a i‖ := by
  let d : ℝ := Fintype.card I
  have hd : 0 ≤ d := Nat.cast_nonneg _
  have hS : ‖∑ i, h i • a i‖ ≤ ∑ i, h i := by
    calc
      ‖∑ i, h i • a i‖ ≤ ∑ i, ‖h i • a i‖ := norm_sum_le _ _
      _ ≤ ∑ i, h i := Finset.sum_le_sum fun i _ => by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hh i)]
        simpa only [mul_one] using mul_le_mul_of_nonneg_left (ha i) (hh i)
  have hLower : (1 - ε) * d ≤ ∑ i, h i := hOverlap.trans hS
  have hVar : ∑ i, (h i - 1) ^ 2 ≤ 2 * ε * d := by
    calc
      ∑ i, (h i - 1) ^ 2 = ∑ i, (h i ^ 2 - 2 * h i + 1) := by
        apply Finset.sum_congr rfl
        intro i hi
        ring
      _ = d - 2 * (∑ i, h i) + d := by
        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hNorm]
        simp [d]
      _ ≤ 2 * ε * d := by linarith
  have habs : 0 ≤ ∑ i, |h i - 1| := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  have hC : (∑ i, |h i - 1|) ^ 2 ≤ d * ∑ i, (h i - 1) ^ 2 := by
    simpa [d, sq_abs] using
      (Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset I) (fun _ => (1 : ℝ)) (fun i => |h i - 1|))
  have hSq : (∑ i, |h i - 1|) ^ 2 ≤ (d * Real.sqrt (2 * ε)) ^ 2 := by
    calc
      _ ≤ d * ∑ i, (h i - 1) ^ 2 := hC
      _ ≤ d * (2 * ε * d) := mul_le_mul_of_nonneg_left hVar hd
      _ = (d * Real.sqrt (2 * ε)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (mul_nonneg (by norm_num) hε)]
        ring
  have hL : ∑ i, |h i - 1| ≤ d * Real.sqrt (2 * ε) :=
    (sq_le_sq₀ habs (mul_nonneg hd (Real.sqrt_nonneg _))).mp hSq
  have hD : ‖∑ i, h i • a i‖ ≤ ‖∑ i, a i‖ + ∑ i, |h i - 1| := by
    have he : ∑ i, h i • a i = (∑ i, a i) + ∑ i, (h i - 1) • a i := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i hi
      rw [sub_smul, one_smul, add_sub_cancel]
    rw [he]
    have hdifference : ‖∑ i, (h i - 1) • a i‖ ≤ ∑ i, |h i - 1| := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      rw [norm_smul, Real.norm_eq_abs]
      simpa only [mul_one] using mul_le_mul_of_nonneg_left (ha i) (abs_nonneg _)
    linarith only [norm_add_le (∑ i, a i) (∑ i, (h i - 1) • a i), hdifference]
  change (1 - ε - Real.sqrt (2 * ε)) * d ≤ _
  change (1 - ε) * d ≤ _ at hOverlap
  rw [sub_mul]
  linarith

end GaussRepeaterNoGo

open MeasureTheory
namespace GaussRepeaterNoGo
/-- A measurable forward record has a branch whose normalized success is as good as a strictly weaker target. -/
theorem select_forward_branch {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    (p f : Ω → ℝ) (t : ℝ) (hp : Integrable p μ) (hf : Integrable f μ)
    (h_prob : ∫ x, p x ∂μ = 1) (h_avg : t < ∫ x, f x ∂μ)
    {good : Ω → Prop} (hgood : ∀ᵐ x ∂μ, good x)
    (hBranch : ∀ᵐ x ∂μ, 0 ≤ p x ∧ (p x = 0 → f x ≤ 0)) :
    ∃ x, good x ∧ 0 < p x ∧ t * p x < f x := by
  by_contra! hnone
  have hle : ∀ᵐ x ∂μ, f x ≤ t * p x := by
    filter_upwards [hgood,hBranch] with x hx hpx
    rcases hpx.1.eq_or_lt with hz | hpos
    · rw [← hz, mul_zero]
      exact hpx.2 hz.symm
    · exact hnone x hx hpos
  have h := integral_mono_ae hf (hp.const_mul t) hle
  rw [integral_const_mul, h_prob, mul_one] at h
  exact (not_le_of_gt h_avg) h


end GaussRepeaterNoGo

open MeasureTheory

namespace GaussRepeaterNoGo

/-- A forward classical record and a positive encoder filter can be removed from the diagonal overlap estimate. -/
theorem _root_.solution {Ω I E : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    [Fintype I] [Nonempty I] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ε : ℝ) (hε₀ : 0 ≤ ε) (hε₁ : ε ≤ 1) (p f : Ω → ℝ)
    (a : Ω → I → E) (h : Ω → I → ℝ)
    (hp : Integrable p μ) (hf : Integrable f μ)
    (h_prob : ∫ x, p x ∂μ = 1) (h_avg : 1 - ε < ∫ x, f x ∂μ)
    (hBranch : ∀ᵐ x ∂μ, 0 ≤ p x ∧ (p x = 0 → f x ≤ 0))
    (hData : ∀ᵐ x ∂μ, (∀ i, ‖a x i‖ ≤ 1) ∧ (∀ i, 0 ≤ h x i) ∧
      (∑ i, (h x i) ^ 2 = (Fintype.card I : ℝ)) ∧
      f x ≤ p x * (‖∑ i, h x i • a x i‖ / (Fintype.card I : ℝ)) ^ 2) :
    ∃ x, 0 < p x ∧
      (1 - ε - Real.sqrt (2 * ε)) * (Fintype.card I : ℝ) ≤ ‖∑ i, a x i‖ := by
  obtain ⟨x,hx,hp₀,hfx⟩ := select_forward_branch p f (1 - ε) hp hf h_prob h_avg hData hBranch
  refine ⟨x,hp₀,forwardFilter_overlap (a x) (h x) ε hε₀ hx.1 hx.2.1 hx.2.2.1 ?_⟩
  let d : ℝ := Fintype.card I
  have hd : 0 < d := Nat.cast_pos.mpr (Fintype.card_pos (α := I))
  let v := ‖∑ i, h x i • a x i‖ / d
  have hv₀ : 0 ≤ v := div_nonneg (norm_nonneg _) hd.le
  have hv : 1 - ε ≤ v ^ 2 := by
    apply le_of_mul_le_mul_right _ hp₀
    exact hfx.le.trans (by simpa [d,v,mul_comm] using hx.2.2.2)
  have hsq : (1 - ε) ^ 2 ≤ v ^ 2 := by
    refine le_trans ?_ hv
    have hε : 0 ≤ ε * (1 - ε) := mul_nonneg hε₀ (sub_nonneg.mpr hε₁)
    nlinarith only [hε]
  have hnorm : 1 - ε ≤ v := (sq_le_sq₀ (sub_nonneg.mpr hε₁) hv₀).mp hsq
  exact (le_div_iff₀ hd).mp hnorm

end GaussRepeaterNoGo
