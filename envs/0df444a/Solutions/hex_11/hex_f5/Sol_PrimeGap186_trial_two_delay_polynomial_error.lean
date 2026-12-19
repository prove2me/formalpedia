-- Prove2me | solution 1 for PrimeGap186.trial_two_delay_polynomial_error
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-19T13:47:01.693038+00:00
-- url     : https://prove2.me/submissions/9ca1acac-bad2-4f2e-8295-9efc7633d6ba

import Mathlib
import Definitions.hex_96.hex_42.Def_PrimeGaps186Defs
import Theorems.hex_38.hex_d8.Thm_PrimeGap186_trial_geometric_kernel
open MeasureTheory Set PrimeGap186
private lemma intErr {a b C : ℝ} (hab : a ≤ b) {f g : ℝ → ℝ}
    (hf : ContinuousOn f (Icc a b)) (hg : Continuous g)
    (he : ∀ x ∈ Icc a b, |f x - g x| ≤ C) :
    |(∫ x in a..b, f x) - ∫ x in a..b, g x| ≤ C * (b-a) := by
  have fi : IntervalIntegrable f volume a b := ContinuousOn.intervalIntegrable (by
    rw [Set.uIcc_of_le hab];exact hf)
  rw [← intervalIntegral.integral_sub fi (hg.intervalIntegrable _ _),← Real.norm_eq_abs,
    ← abs_of_nonneg (sub_nonneg.mpr hab)]
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  intro x hx
  rw [Set.uIoc_of_le hab] at hx
  rw [Real.norm_eq_abs]
  exact he x ⟨hx.1.le,hx.2⟩

set_option maxHeartbeats 1500000 in
theorem solution (k x : ℝ) (hk : 0 < k) (hx : k ≤ x) (hu : x ≤ 3*k) (n : ℕ) :
    let R := fun t : ℝ => (∑ i ∈ Finset.range n, (1-t/(2*k))^i) / (2*k)
    let P := fun t : ℝ => ∫ u in k..t, R u
    let Q := fun t : ℝ => ∫ u in 2*k..t, P (u-k) * R u
    let f := 1 - Real.log (x/k) + if x ≤ 2*k then 0 else
        ∫ u in 2*k..x, Real.log ((u-k)/k) / u
    |f - (1 - P x + if x ≤ 2*k then 0 else Q x)| ≤ 7 * (1/2:ℝ)^n := by
  intro R P Q f
  let ε := (1/2:ℝ)^n
  have ep : 0 < ε := by unfold ε;positivity
  have cr : Continuous R := by unfold R;fun_prop
  have cp : Continuous P := intervalIntegral.continuous_primitive cr.intervalIntegrable k
  have e (y : ℝ) (hy : k ≤ y) (hu' : y ≤ 3*k) :
      |Real.log (y/k) - P y| ≤ 2*ε := by
    rw [← integral_one_div_of_pos hk (hk.trans_le hy)]
    refine (intErr (C := ε/k) hy (f := fun u => 1/u) (g := R) ?_ cr ?_).trans ?_
    · exact continuousOn_const.div continuousOn_id (fun t ht => (hk.trans_le ht.1).ne')
    · intro t ht
      exact (trial_geometric_kernel k t hk ht.1 (ht.2.trans hu') n).2.2
    · calc
        _ ≤ ε/k * (2*k) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ = _ := by field_simp
  have ex := e x hx hu
  unfold f
  by_cases h : x ≤ 2*k
  · rw [if_pos h,if_pos h]
    change _ ≤ 7*ε
    exact abs_le.mpr ⟨by linarith [(abs_le.mp ex).2],by linarith [(abs_le.mp ex).1]⟩
  rw [if_neg h,if_neg h]
  let g := fun u : ℝ => Real.log ((u-k)/k) / u
  have H (t : ℝ) (ht : t ∈ Icc (2*k) x) : k ≤ t-k ∧ t-k ≤ 2*k ∧ 0 < t :=
    ⟨by linarith [ht.1],by linarith [ht.2],by linarith [ht.1]⟩
  have cg : ContinuousOn g (Icc (2*k) x) := by
    apply ContinuousOn.div _ continuousOn_id (fun t ht => (H t ht).2.2.ne')
    apply ContinuousOn.log (by fun_prop)
    intro t ht
    exact (div_pos (hk.trans_le (H t ht).1) hk).ne'
  have ee : |(∫ u in 2*k..x, g u) - Q x| ≤ 5*ε := by
    refine (intErr (C := 5*ε/k) (le_of_not_ge h) cg
      (show Continuous (fun t => P (t-k) * R t) by fun_prop) ?_).trans ?_
    · intro t ht
      obtain ⟨hl,hh,hp⟩ := H t ht
      have E := e (t-k) hl (by linarith)
      have logb : |Real.log ((t-k)/k)| ≤ 1 := by
        rw [abs_of_nonneg (Real.log_nonneg ((one_le_div hk).mpr hl))]
        exact (Real.log_le_sub_one_of_pos (div_pos (hk.trans_le hl) hk)).trans
          (by linarith [(div_le_iff₀ hk).mpr hh])
      obtain ⟨r0,ru,re⟩ := trial_geometric_kernel k t hk (by linarith [ht.1]) (ht.2.trans hu) n
      let l := Real.log ((t-k)/k)
      have eq : g t - P (t-k) * R t = l*(1/t-R t) + (l-P (t-k))*R t := by unfold l g;ring
      rw [eq]
      apply (abs_add_le _ _).trans
      rw [abs_mul,abs_mul,abs_of_nonneg (show 0 ≤ R t from r0)]
      calc
        _ ≤ 1 * (ε/k) + (2*ε)*(2/k) :=
          add_le_add (mul_le_mul logb re (abs_nonneg _) zero_le_one)
            (mul_le_mul E ru r0 (by positivity))
        _ = _ := by ring
    · calc
        _ ≤ 5*ε/k * k := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ = _ := div_mul_cancel₀ _ hk.ne'
  change |1 - Real.log (x/k) + (∫ u in 2*k..x, g u) - (1 - P x + Q x)| ≤ 7*ε
  exact abs_le.mpr ⟨by linarith [(abs_le.mp ex).2,(abs_le.mp ee).1],
    by linarith [(abs_le.mp ex).1,(abs_le.mp ee).2]⟩
