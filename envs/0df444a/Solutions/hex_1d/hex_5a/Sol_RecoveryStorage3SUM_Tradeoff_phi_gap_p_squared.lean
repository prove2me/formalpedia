-- Prove2me | solution 1 for RecoveryStorage3SUM.Tradeoff.phi_gap_p_squared
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T19:12:45.021067+00:00
-- url     : https://prove2.me/submissions/16862cf0-9f89-477c-b46c-1a536734ead8

import Mathlib

set_option autoImplicit false

theorem solution (cls out : Finset (ℤ × ℤ)) (p c : ℤ) (hp : 0 < p) (h : out ⊆ cls)
    (hcls : ∀ x ∈ cls, (x.1 + x.2) % p = c % p) :
    p ^ 2 * (((cls \ out).filter (fun x => x.1 + x.2 ≠ c)).card : ℤ) ≤
      ∑ x ∈ cls, (x.1 + x.2 - c) ^ 2 - ∑ x ∈ out, (x.1 + x.2 - c) ^ 2 := by
  rw [← Finset.sum_sdiff h, add_sub_cancel_right]
  calc p ^ 2 * (((cls \ out).filter (fun x => x.1 + x.2 ≠ c)).card : ℤ)
      = ∑ x ∈ (cls \ out).filter (fun x => x.1 + x.2 ≠ c), p ^ 2 := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
    _ ≤ ∑ x ∈ (cls \ out).filter (fun x => x.1 + x.2 ≠ c), (x.1 + x.2 - c) ^ 2 := by
        refine Finset.sum_le_sum (fun x hx => ?_)
        simp only [Finset.mem_filter, Finset.mem_sdiff] at hx
        have hne : x.1 + x.2 - c ≠ 0 := sub_ne_zero.mpr hx.2
        have hdvd : p ∣ x.1 + x.2 - c := by
          have := hcls x hx.1.1
          exact Int.ModEq.dvd this.symm
        have habs : p ≤ |x.1 + x.2 - c| :=
          Int.le_of_dvd (abs_pos.mpr hne) ((dvd_abs _ _).mpr hdvd)
        calc p ^ 2 ≤ |x.1 + x.2 - c| ^ 2 := pow_le_pow_left₀ hp.le habs 2
          _ = (x.1 + x.2 - c) ^ 2 := sq_abs _
    _ ≤ ∑ x ∈ cls \ out, (x.1 + x.2 - c) ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun _ _ _ => sq_nonneg _)
