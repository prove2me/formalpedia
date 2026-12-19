-- Prove2me | solution 1 for PrimeGap186.renewal_laplace_derivative
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-19T12:59:28.516636+00:00
-- url     : https://prove2.me/submissions/66250e1d-0b54-4fa7-9d59-23f6de83e710

import Mathlib
import Definitions.hex_96.hex_42.Def_PrimeGaps186Defs
open MeasureTheory Set Filter Real
open scoped Topology
set_option maxHeartbeats 2000000 in
theorem solution (k : ℝ) (hk : 0 < k) (F : ℝ → ℝ)
    (hc : Continuous F) (hz : ∀ x, x ≤ 0 → F x = 0)
    (hb : ∀ x, F x ∈ Icc (0:ℝ) 1)
    (hd : ∀ x : ℝ, 0 < x → HasDerivAt F ((F x - F (x-k))/x) x) :
    let L := fun s : ℝ => ∫ t : ℝ in Ioi 0, Real.exp (-t) * F (k*t/s)
    ∀ s : ℝ, 0 < s → HasDerivAt L ((Real.exp (-s)-1)/s * L s) s := by
  intro L s hs
  let μ : Measure ℝ := volume.restrict (Ioi 0)
  let A := fun x t : ℝ => exp (-t) * F (k*t/x)
  let B := fun x t : ℝ => exp (-t) * F (k*t/x-k)
  let D := fun x t : ℝ => (B x t - A x t) / x
  have ha (x : ℝ) : AEStronglyMeasurable (A x) μ :=
    (show Continuous (A x) by unfold A; fun_prop).aestronglyMeasurable
  have hb' (x : ℝ) : AEStronglyMeasurable (B x) μ :=
    (show Continuous (B x) by unfold B; fun_prop).aestronglyMeasurable
  have he : Integrable (fun t => exp (-t)) μ := integrableOn_exp_neg_Ioi 0
  have ia : Integrable (A s) μ := by
    apply he.mono' (ha s)
    filter_upwards with t
    rw [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ A s t from mul_nonneg (exp_pos _).le (hb _).1)]
    exact mul_le_of_le_one_right (exp_pos _).le (hb _).2
  have ib : Integrable (B s) μ := by
    apply he.mono' (hb' s)
    filter_upwards with t
    rw [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ B s t from mul_nonneg (exp_pos _).le (hb _).1)]
    exact mul_le_of_le_one_right (exp_pos _).le (hb _).2
  have hh : HasDerivAt L (∫ t, D s t ∂μ) s := by
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := A) (F' := D)
      (μ := μ) (bound := fun t => exp (-t) / (s/2))
      (Ioi_mem_nhds (half_lt_self hs)) (Eventually.of_forall ha) ia
      (show Continuous (D s) by unfold D A B; fun_prop).aestronglyMeasurable ?_
      (he.div_const _) ?_).2
    · filter_upwards with t
      intro x hx
      have hx' : s/2 < x := hx
      have hp : 0 < x := by linarith
      unfold D B A
      rw [Real.norm_eq_abs,abs_div,abs_of_pos hp,← mul_sub,abs_mul,abs_of_pos (exp_pos _)]
      refine div_le_div₀ (exp_pos _).le (mul_le_of_le_one_right (exp_pos _).le ?_) (half_pos hs) hx'.le
      exact abs_le.mpr ⟨by linarith [(hb (k*t/x-k)).1,(hb (k*t/x)).2],
        by linarith [(hb (k*t/x-k)).2,(hb (k*t/x)).1]⟩
    · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
      intro x hx
      have hx' : s/2 < x := hx
      have hp : 0 < x := by linarith
      have ht' : 0 < t := ht
      have d := (hd (k*t/x) (by positivity)).comp x ((hasDerivAt_const x (k*t)).div (hasDerivAt_id' x) hp.ne')
      convert! d.const_mul (exp (-t)) using 1
      unfold D A B
      field_simp <;> ring
  have shift : (∫ t, B s t ∂μ) = exp (-s) * L s := by
    have e (t : ℝ) : B s t = exp (-s) * A s (t-s) := by
      unfold B A
      rw [← mul_assoc,← Real.exp_add,show -s + -(t-s) = -t by ring,
        show k*(t-s)/s = k*t/s-k by field_simp <;> ring]
    change (∫ t in Ioi (0:ℝ), B s t) = exp (-s) * ∫ t in Ioi (0:ℝ), A s t
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero (f := B s) (by
      intro t ht
      have h : t ≤ 0 := le_of_not_gt ht
      have u := div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hk.le h) hs.le
      simp [B,hz _ (show k*t/s-k ≤ 0 by linarith)]),
      setIntegral_eq_integral_of_forall_compl_eq_zero (f := A s) (by
      intro t ht
      have h : t ≤ 0 := le_of_not_gt ht
      simp [A,hz _ (div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hk.le h) hs.le)])]
    simp_rw [e]
    rw [integral_const_mul,integral_sub_right_eq_self]
  unfold D at hh
  rw [integral_div,integral_sub ib ia,shift] at hh
  convert! hh using 1
  change _ = (exp (-s)*L s - L s)/s
  ring
