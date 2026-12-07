-- Prove2me | solution 1 for ApproxGKR.eq_C_8_fourier
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-06T17:57:28.361867+00:00
-- url     : https://prove2.me/submissions/69b7b357-77d4-4378-9643-7a33290df413

import Mathlib
import Definitions.hex_55.hex_d9.Def_ApproxGKR_root

open ApproxGKR

lemma approxGKR8_root_eq_pow (h a : ℕ) :
    root h a = Complex.exp (2 * Real.pi * Complex.I / h) ^ a := by
  rw [root, ← Complex.exp_nat_mul]; congr 1; ring

lemma approxGKR8_isPrimitiveRoot (h : ℕ) (hh : 1 ≤ h) :
    IsPrimitiveRoot (Complex.exp (2 * Real.pi * Complex.I / h)) h :=
  Complex.isPrimitiveRoot_exp h (by omega)

lemma approxGKR8_prim_sum {μ : ℂ} {h : ℕ} (hμ : IsPrimitiveRoot μ h) (k : ℕ) :
    ∑ a : Fin h, (μ ^ a.val) ^ k = if h ∣ k then (h : ℂ) else 0 := by
  rw [Fin.sum_univ_eq_sum_range (fun a => (μ ^ a) ^ k)]
  simp_rw [← pow_mul, mul_comm _ k, pow_mul]
  split_ifs with hk
  · rw [(hμ.pow_eq_one_iff_dvd k).mpr hk]; simp
  · have h1 : μ ^ k ≠ 1 := fun he => hk ((hμ.pow_eq_one_iff_dvd k).mp he)
    rw [geom_sum_eq h1, ← pow_mul, mul_comm, pow_mul, hμ.pow_eq_one, one_pow, sub_self, zero_div]

lemma approxGKR8_root_sum (h : ℕ) (hh : 1 ≤ h) (k : ℕ) :
    ∑ a : Fin h, root h a.val ^ k = if h ∣ k then (h : ℂ) else 0 := by
  simp_rw [approxGKR8_root_eq_pow]
  exact approxGKR8_prim_sum (approxGKR8_isPrimitiveRoot h hh) k

lemma approxGKR8_root_inv_sum (h : ℕ) (hh : 1 ≤ h) (k : ℕ) :
    ∑ a : Fin h, (root h a.val)⁻¹ ^ k = if h ∣ k then (h : ℂ) else 0 := by
  simp_rw [approxGKR8_root_eq_pow, ← inv_pow]
  exact approxGKR8_prim_sum (approxGKR8_isPrimitiveRoot h hh).inv k

lemma approxGKR8_norm_root_inv (h a : ℕ) (hh : 1 ≤ h) : ‖(root h a)⁻¹‖ = 1 := by
  rw [approxGKR8_root_eq_pow, norm_inv, norm_pow,
    (approxGKR8_isPrimitiveRoot h hh).norm'_eq_one (by omega), one_pow, inv_one]

lemma approxGKR8_root_ne_zero (h a : ℕ) : root h a ≠ 0 := Complex.exp_ne_zero _

/-- Sum over `t` of `r_t^n (r_t⁻¹)^a` for `n, a < J`. -/
lemma approxGKR8_mono_sum (J : ℕ) (hJ : 1 ≤ J) (n a : ℕ) (hn : n < J) (ha : a < J) :
    ∑ t : Fin J, root J t.val ^ n * (root J t.val)⁻¹ ^ a = if n = a then (J : ℂ) else 0 := by
  rcases le_total a n with h | h
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
    have : ∀ t : Fin J, root J t.val ^ (a + k) * (root J t.val)⁻¹ ^ a = root J t.val ^ k := by
      intro t
      rw [pow_add, inv_pow, mul_comm (_ ^ a), mul_assoc,
        mul_inv_cancel₀ (pow_ne_zero _ (approxGKR8_root_ne_zero _ _)), mul_one]
    simp_rw [this, approxGKR8_root_sum J hJ]
    by_cases hk : k = 0
    · subst hk; simp
    · have : ¬ J ∣ k := fun hd => hk (Nat.eq_zero_of_dvd_of_lt hd (by omega))
      simp [this, hk]
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
    have : ∀ t : Fin J, root J t.val ^ n * (root J t.val)⁻¹ ^ (n + k) =
        (root J t.val)⁻¹ ^ k := by
      intro t
      rw [pow_add, ← mul_assoc, inv_pow,
        mul_inv_cancel₀ (pow_ne_zero _ (approxGKR8_root_ne_zero _ _)), one_mul]
    simp_rw [this, approxGKR8_root_inv_sum J hJ]
    by_cases hk : k = 0
    · subst hk; simp
    · have : ¬ J ∣ k := fun hd => hk (Nat.eq_zero_of_dvd_of_lt hd (by omega))
      simp [this, hk]

lemma approxGKR8_inversion (f : Polynomial ℂ) (D J : ℕ) (hf : f.natDegree ≤ D) (hJ : D < J)
    (a : ℕ) (ha : a ≤ D) :
    f.coeff a = (J : ℂ)⁻¹ * ∑ t : Fin J, f.eval (root J t.val) * ((root J t.val)⁻¹) ^ a := by
  have hJ0 : (J : ℂ) ≠ 0 := by exact_mod_cast (show J ≠ 0 by omega)
  have key : ∑ t : Fin J, f.eval (root J t.val) * ((root J t.val)⁻¹) ^ a = J * f.coeff a := by
    simp_rw [Polynomial.eval_eq_sum_range' (show f.natDegree < D + 1 by omega),
      Finset.sum_mul]
    rw [Finset.sum_comm]
    simp_rw [mul_assoc, ← Finset.mul_sum]
    rw [Finset.sum_eq_single a]
    · rw [approxGKR8_mono_sum J (by omega) a a (by omega) (by omega), if_pos rfl, mul_comm]
    · intro n hn hna
      rw [approxGKR8_mono_sum J (by omega) n a (by simp at hn; omega) (by omega), if_neg hna,
        mul_zero]
    · intro h; simp at h; omega
  rw [key, ← mul_assoc, inv_mul_cancel₀ hJ0, one_mul]

theorem solution (f : Polynomial ℂ) (D J : ℕ) (hf : f.natDegree ≤ D) (hJ : D < J) :
    (∀ a, a ≤ D →
      f.coeff a = (J : ℂ)⁻¹ * ∑ t : Fin J, f.eval (root J t.val) * ((root J t.val)⁻¹) ^ a) ∧
    (∀ (eev : ℝ) (et : Fin J → ℂ), (∀ t, ‖et t - f.eval (root J t.val)‖ ≤ eev) →
      ∀ a, a ≤ D →
        ‖(J : ℂ)⁻¹ * ∑ t : Fin J, et t * ((root J t.val)⁻¹) ^ a - f.coeff a‖ ≤ eev) := by
  refine ⟨approxGKR8_inversion f D J hf hJ, ?_⟩
  intro eev et het a ha
  rw [approxGKR8_inversion f D J hf hJ a ha, ← mul_sub, ← Finset.sum_sub_distrib]
  simp_rw [← sub_mul]
  have hJpos : (0 : ℝ) < J := by exact_mod_cast (show 0 < J by omega)
  rw [norm_mul, norm_inv, Complex.norm_natCast]
  have hb : ‖∑ t : Fin J, (et t - f.eval (root J t.val)) * (root J t.val)⁻¹ ^ a‖ ≤ J * eev := by
    refine (norm_sum_le _ _).trans ?_
    calc ∑ t : Fin J, ‖(et t - f.eval (root J t.val)) * (root J t.val)⁻¹ ^ a‖
        ≤ ∑ _t : Fin J, eev := by
          refine Finset.sum_le_sum fun t _ => ?_
          rw [norm_mul, norm_pow, approxGKR8_norm_root_inv J t.val (by omega), one_pow, mul_one]
          exact het t
      _ = J * eev := by simp
  calc (J : ℝ)⁻¹ * _ ≤ (J : ℝ)⁻¹ * (J * eev) :=
        mul_le_mul_of_nonneg_left hb (inv_nonneg.mpr hJpos.le)
    _ = eev := by field_simp
