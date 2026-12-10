-- Prove2me | solution 1 for ExactEmbezzlement.lemma_4_14
-- status  : ACCEPTED   (prove)
-- author  : @mambocab
-- created : 2026-12-10T03:34:53.297016+00:00
-- url     : https://prove2.me/submissions/3875974a-524e-432a-a962-fb75e26f4226

import Mathlib

theorem solution (d : ℕ) (hd : 2 ≤ d) (p : Polynomial ℤ) (h0 : p.eval 0 = -1)
    (h1 : p.eval 1 = (d : ℤ) - 1) (hcoeff : ∀ n, 1 ≤ n → 0 ≤ p.coeff n) :
    ∃! x : ℝ, x ∈ Set.Ioo (0 : ℝ) 1 ∧ Polynomial.aeval x p = 0 := by
  have hc0 : p.coeff 0 = -1 := by rw [Polynomial.coeff_zero_eq_eval_zero, h0]
  -- Otherwise p is the constant -1, contradicting p(1) = d - 1 ≥ 1.
  obtain ⟨k, hk1, hkpos⟩ : ∃ k, 1 ≤ k ∧ 0 < p.coeff k := by
    by_contra! hcon
    have hzero : ∀ n ∈ Finset.range (p.natDegree + 1), n ≠ 0 → p.coeff n * 1 ^ n = 0 :=
      fun n _ hn => by
        have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.2 hn
        rw [le_antisymm (hcon n hn1) (hcoeff n hn1), zero_mul]
    have heval : p.eval 1 = p.coeff 0 := by
      rw [Polynomial.eval_eq_sum_range,
        Finset.sum_eq_single_of_mem 0 (Finset.mem_range.2 (Nat.succ_pos _)) hzero,
        pow_zero, mul_one]
    omega
  have hkmem : k ∈ Finset.range (p.natDegree + 1) :=
    Finset.mem_range_succ_iff.2 (Polynomial.le_natDegree_of_ne_zero hkpos.ne')
  have hsum (x : ℝ) :
      Polynomial.aeval x p = ∑ n ∈ Finset.range (p.natDegree + 1), (p.coeff n : ℝ) * x ^ n := by
    simp only [Polynomial.aeval_eq_sum_range, zsmul_eq_mul]
  -- Each term is non-decreasing in x ≥ 0, and the x ^ k term is strictly increasing.
  have hmono : StrictMonoOn (fun x : ℝ => Polynomial.aeval x p) (Set.Icc 0 1) := by
    intro x hx y _ hxy
    simp only [hsum]
    refine Finset.sum_lt_sum (fun n _ => ?_) ⟨k, hkmem, ?_⟩
    · obtain rfl | hn := Nat.eq_zero_or_pos n
      · simp only [pow_zero, le_refl]
      · exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx.1 hxy.le n)
          (Int.cast_nonneg (hcoeff n hn))
    · exact mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hxy hx.1 (by omega)) (Int.cast_pos.2 hkpos)
  have hat0 : Polynomial.aeval (0 : ℝ) p = -1 := by
    simpa only [algebraMap_int_eq, eq_intCast, Int.cast_zero, Polynomial.coe_aeval_eq_eval, h0,
      Int.reduceNeg, Int.cast_neg, Int.cast_one] using Polynomial.aeval_algebraMap_apply ℝ (0 : ℤ) p
  have hat1 : Polynomial.aeval (1 : ℝ) p = (d : ℝ) - 1 := by
    simpa only [algebraMap_int_eq, eq_intCast, Int.cast_one, Polynomial.coe_aeval_eq_eval, h1,
      Int.cast_sub, Int.cast_natCast] using Polynomial.aeval_algebraMap_apply ℝ (1 : ℤ) p
  have hd' : (2 : ℝ) ≤ d := Nat.ofNat_le_cast.2 hd
  obtain ⟨x, hx, hxz⟩ : ∃ x ∈ Set.Ioo (0 : ℝ) 1, Polynomial.aeval x p = 0 :=
    intermediate_value_Ioo zero_le_one (Polynomial.continuous_aeval p).continuousOn
      ⟨by rw [hat0]; norm_num, by rw [hat1]; linarith⟩
  exact ⟨x, ⟨hx, hxz⟩, fun y ⟨hy, hyz⟩ =>
    hmono.injOn (Set.Ioo_subset_Icc_self hy) (Set.Ioo_subset_Icc_self hx) (hyz.trans hxz.symm)⟩
