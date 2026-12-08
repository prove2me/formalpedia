-- Prove2me | solution 1 for LoeffenRenaud2010.Bridges.uniform_secant_error_of_lipschitz_derivative
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T12:18:13.706224+00:00
-- url     : https://prove2.me/submissions/6c44c124-72a9-463e-b075-e5a4347e51d1

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Slope

open Set
set_option autoImplicit false

theorem solution (f : ℝ → ℝ) (a b M : ℝ) (hM : 0 ≤ M)
    (hc : ContinuousOn f (Icc a b))
    (hd : ∀ t ∈ Ioo a b, DifferentiableAt ℝ f t)
    (hLip : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, |deriv f x-deriv f y| ≤ M*|x-y|)
    (x y : ℝ) (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) (hxy : y ≠ x) :
    |slope f x y-deriv f x| ≤ M*|y-x| := by
  obtain ⟨z,hz,hzf,hzx⟩ : ∃ z ∈ Icc a b, slope f x y = deriv f z ∧ |z-x| ≤ |y-x| := by
    rcases lt_or_gt_of_ne hxy with hyx|hxy'
    · obtain ⟨z,hz,h⟩ := exists_deriv_eq_slope' f hyx (hc.mono (Icc_subset_Icc hy.1 hx.2))
        (fun z hz => (hd z ⟨hy.1.trans_lt hz.1,hz.2.trans_le hx.2⟩).differentiableWithinAt)
      refine ⟨z,⟨hy.1.trans hz.1.le,hz.2.le.trans hx.2⟩,?_ ,?_⟩
      · rw [slope_comm]
        exact h.symm
      · rw [abs_of_neg (sub_neg.mpr hz.2),abs_of_neg (sub_neg.mpr hyx)]
        linarith [hz.1]
    · obtain ⟨z,hz,h⟩ := exists_deriv_eq_slope' f hxy' (hc.mono (Icc_subset_Icc hx.1 hy.2))
        (fun z hz => (hd z ⟨hx.1.trans_lt hz.1,hz.2.trans_le hy.2⟩).differentiableWithinAt)
      refine ⟨z,⟨hx.1.trans hz.1.le,hz.2.le.trans hy.2⟩,h.symm,?_⟩
      rw [abs_of_pos (sub_pos.mpr hz.1),abs_of_pos (sub_pos.mpr hxy')]
      linarith [hz.2]
  rw [hzf]
  exact (hLip z hz x hx).trans (mul_le_mul_of_nonneg_left hzx hM)
