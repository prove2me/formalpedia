-- Prove2me | solution 1 for Gadjev2026Hardy.thm_upper
-- status  : ACCEPTED   (prove)
-- author  : @solvestairs
-- created : 2026-12-19T06:55:19.473483+00:00
-- url     : https://prove2.me/submissions/2b0d1d89-c5a3-4422-a3bd-cb300e5bf854

import Theorems.hex_a3.hex_89.Thm_Gadjev2026Hardy_dConst_le

open Gadjev2026Hardy Finset Real

namespace HardyDeficit

variable {p x y : ℝ}

private lemma step_pow (hp : 1 ≤ p) (hx : 0 ≤ x) : x ^ (p - 1) * x = x ^ p := by
  simpa only [sub_add_cancel, rpow_one] using
    (rpow_add_of_nonneg hx (sub_nonneg.mpr hp) (show (0:ℝ) ≤ 1 by norm_num)).symm

private lemma tangent (hp : 1 < p) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    p*y*x^(p-1) - (p-1)*x^p ≤ y^p := by
  have hc : p.HolderConjugate (p/(p-1)) := (holderConjugate_iff_eq_conjExponent hp).mpr rfl
  have h := young_inequality_of_nonneg hy (rpow_nonneg hx (p-1)) hc
  have h1 : 0 < p-1 := by linarith
  have h0 : 0 < p := by linarith
  rw [← rpow_mul hx, show (p-1)*(p/(p-1)) = p by field_simp] at h
  field_simp at h
  linarith

/-- A quadratic remainder at the tangent to the p-th power. -/
private lemma quadratic (hp : 2 < p) (hx : 0 ≤ x) (hy : 0 ≤ y) (t : ℝ) :
    (p-1)*(2*t*(y-x)*x^(p-1)-t^2*x^p) ≤ y^p - p*y*x^(p-1) + (p-1)*x^p := by
  have h := mul_le_mul_of_nonneg_right (tangent (show 1 < p-1 by linarith) hx hy) hy
  rw [step_pow (by linarith) hy] at h
  have e := step_pow (show 1 ≤ p-1 by linarith) hx
  have e' := step_pow (show 1 ≤ p by linarith) hx
  have hs := mul_nonneg (mul_nonneg (show 0 ≤ p-1 by linarith)
    (sq_nonneg (y - (1+t)*x))) (rpow_nonneg hx (p-1-1))
  linear_combination h + hs + (p-1)*(x*(1+t)^2 - 2*(1+t)*y)*e + (p-1)*(1+t^2)*e'

private lemma local_bound (hp : 2 < p) {k a : ℝ} (hk : 1 ≤ k)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (ha : 0 ≤ a) (hm : k*x = (k-1)*y+a)
    {t : ℝ} (ht : 0 ≤ t) :
    (conjExp p + 2*t)*(k*x^p - (k-1)*y^p) + (1-(p-1)*t^2)*x^p ≤ conjExp p ^ p * a^p := by
  have hp1 : 1 < p := by linarith
  have hq : 0 < conjExp p := div_pos (by linarith) (by linarith)
  have he : conjExp p * (p-1) = p := div_mul_cancel₀ _ (by linarith)
  have hxy : k*x^p - (k-1)*y^p ≤ (p-1)*(conjExp p*a-x)*x^(p-1) := by
    have h := mul_le_mul_of_nonneg_left (tangent hp1 hx hy) (sub_nonneg.mpr hk)
    linear_combination h + p*x^(p-1)*hm - a*x^(p-1)*he - (k*p-p+1)*step_pow hp1.le hx
  rw [← mul_rpow hq.le ha]
  have h := mul_le_mul_of_nonneg_left hxy (show 0 ≤ conjExp p + 2*t by positivity)
  linear_combination h + quadratic hp hx (mul_nonneg hq.le ha) t +
    (conjExp p*a-x)*x^(p-1)*he - p*step_pow hp1.le hx

private noncomputable def avg (a : ℕ → ℝ) (k : ℕ) := (1 / (k:ℝ)) * ∑ j ∈ Icc 1 k, a j

private lemma scaled_avg (a : ℕ → ℝ) (k : ℕ) :
    (k:ℝ) * avg a k = ∑ j ∈ Icc 1 k, a j := by
  cases k with
  | zero => simp
  | succ k => unfold avg; field_simp

private lemma avg_nonneg {a : ℕ → ℝ} (ha : ∀ i, 0 ≤ a i) (k : ℕ) : 0 ≤ avg a k :=
  mul_nonneg (by positivity) (sum_nonneg fun i _ => ha i)


variable {a : ℕ → ℝ} {n : ℕ}

private noncomputable def mass (p : ℝ) (a : ℕ → ℝ) (k : ℕ) :=
  (k:ℝ) * avg a k ^ p

private noncomputable def gap (p : ℝ) (a : ℕ → ℝ) (k : ℕ) :=
  conjExp p ^ p * powSum p k a - hardyLHS p k a - conjExp p * mass p a k

private lemma succ_gap (hp : 2 < p) (ha : ∀ i, 0 ≤ a i) (k : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    2*t*(mass p a (k+1) - mass p a k) ≤
      gap p a (k+1) - gap p a k + (p-1)*t^2*avg a (k+1)^p := by
  have he : ((k:ℝ)+1)*avg a (k+1) = ((k:ℝ)+1-1) * avg a k + a (k+1) := by
    rw [add_sub_cancel_right, ← Nat.cast_succ, scaled_avg, scaled_avg,
      sum_Icc_succ_top (by omega)]
  have h := local_bound hp (by simp) (avg_nonneg ha _) (avg_nonneg ha _) (ha _) he ht
  simp only [add_sub_cancel_right] at h
  have e : hardyLHS p (k+1) a = hardyLHS p k a + avg a (k+1)^p :=
    sum_Icc_succ_top (by omega) (fun j => avg a j ^ p)
  unfold gap mass powSum
  rw [sum_Icc_succ_top (by omega), e]
  rw [Nat.cast_succ]
  linear_combination h

private lemma prefix_bound (hp : 2 < p) (ha : ∀ i, 0 ≤ a i) (k : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    2*t*mass p a k ≤ gap p a k + (p-1)*t^2*hardyLHS p k a := by
  induction k with
  | zero => simp [gap, mass, powSum, hardyLHS]
  | succ k ih =>
    have e : hardyLHS p (k+1) a = hardyLHS p k a + avg a (k+1)^p :=
      sum_Icc_succ_top (by omega) (fun j => avg a j ^ p)
    rw [e]
    linear_combination ih + succ_gap hp ha k ht

private lemma total_gap (hp : 2 < p) (ha : ∀ i, 0 ≤ a i) {k : ℕ} (hk : k ≤ n)
    {t : ℝ} (ht : 0 ≤ t) :
    2*t*mass p a k ≤ conjExp p ^ p * powSum p n a - hardyLHS p n a +
      (p-1)*t^2*hardyLHS p n a := by
  have hm : Monotone (gap p a) := monotone_nat_of_le_succ fun i => by
    simpa using succ_gap hp ha i (le_refl (0:ℝ))
  have hl : hardyLHS p k a ≤ hardyLHS p n a :=
    sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc le_rfl hk)
      (fun i _ _ => rpow_nonneg (avg_nonneg ha i) _)
  have hq : 0 < conjExp p := div_pos (by linarith) (by linarith)
  have hn : 0 ≤ mass p a n := mul_nonneg (by positivity) (rpow_nonneg (avg_nonneg ha n) p)
  apply (prefix_bound hp ha k ht).trans
  apply add_le_add
  · exact (hm hk).trans (sub_le_self _ (mul_nonneg hq.le hn))
  · exact mul_le_mul_of_nonneg_left hl (mul_nonneg (by linarith) (sq_nonneg t))


private lemma harmonic_bound (hp : 2 < p) (ha : ∀ i, 0 ≤ a i) (hn : 2 ≤ n)
    {t : ℝ} (ht : 0 ≤ t) :
    2*t*hardyLHS p n a ≤ 3 * log n * (conjExp p ^ p * powSum p n a -
        hardyLHS p n a + (p-1)*t^2*hardyLHS p n a) := by
  let G := conjExp p ^ p * powSum p n a - hardyLHS p n a + (p-1)*t^2*hardyLHS p n a
  have g : 0 ≤ G := by simpa [mass] using total_gap hp ha (Nat.zero_le n) ht
  have hh : ∑ k ∈ Icc 1 n, (k:ℝ)⁻¹ ≤ 3 * log n := by
    have h := harmonic_le_one_add_log n
    rw [harmonic_eq_sum_Icc] at h
    push_cast at h
    have e : log 2 ≤ log n := log_le_log (by norm_num) (by exact_mod_cast hn)
    linarith [log_two_gt_d9]
  calc
    _ ≤ (∑ k ∈ Icc 1 n, (k:ℝ)⁻¹) * G := by
      unfold hardyLHS
      rw [mul_sum, sum_mul]
      refine sum_le_sum fun k hk => ?_
      obtain ⟨hl,hu⟩ := mem_Icc.mp hk
      have hk0 : 0 < (k:ℝ) := by exact_mod_cast (show 0 < k by omega)
      have h := total_gap hp ha hu ht
      rw [le_inv_mul_iff₀ hk0]
      rw [mul_left_comm]
      exact h
    _ ≤ _ := mul_le_mul_of_nonneg_right hh g

private lemma optimize {A B D L : ℝ} (hD : 1 ≤ D) (hL : 1 ≤ L) (hB : 0 ≤ B)
    (h : ∀ t : ℝ, 0 ≤ t → 2*t*A ≤ L*(B-A+D*t^2*A)) :
    A ≤ (1-1/(2*D*L^2))*B := by
  have hd : 0 < D := by linarith
  have hl : 0 < L := by linarith
  have e := h (1/(D*L)) (by positivity)
  field_simp at e
  have hdl : 1 ≤ D*L^2 := one_le_mul_of_one_le_of_one_le hD (one_le_pow₀ hL)
  have he : (D*L^2+1)*A ≤ D*L^2*B := by linarith
  apply le_of_mul_le_mul_left _ (show 0 < D*L^2+1 by positivity)
  apply he.trans
  field_simp
  nlinarith [mul_nonneg (sub_nonneg.mpr hdl) hB]

end HardyDeficit

open HardyDeficit

theorem solution {p : ℝ} (hp : 2 < p) :
    ∃ c₂ : ℝ, 0 < c₂ ∧ ∀ n : ℕ, 2 ≤ n →
      dConst p n ≤ conjExp p ^ p - c₂ / Real.log n ^ 2 := by
  have hd : 1 ≤ p-1 := by linarith
  have hq : 0 < conjExp p := div_pos (by linarith) (by linarith)
  refine ⟨conjExp p ^ p / (18*(p-1)), by positivity, ?_⟩
  intro n hn
  have hl : log 2 ≤ log n := log_le_log (by norm_num) (by exact_mod_cast hn)
  have hL : 1 ≤ 3 * log n := by linarith [log_two_gt_d9]
  apply dConst_le (by linarith) (by omega)
  intro a ha
  have hv : 0 ≤ powSum p n a := sum_nonneg fun k _ => rpow_nonneg (ha k) _
  have h := optimize hd hL (mul_nonneg (rpow_nonneg hq.le p) hv)
    (fun _ ht => harmonic_bound hp ha hn ht)
  apply h.trans
  apply le_of_eq
  have hln : 0 < log n := by linarith
  have hd0 : 0 < p-1 := by linarith
  field_simp
  ring

