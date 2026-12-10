-- Prove2me | solution 1 for SparseReznick.Psatz.lemma_3_2
-- status  : ACCEPTED   (prove)
-- author  : @mambocab
-- created : 2026-12-10T03:35:01.088669+00:00
-- url     : https://prove2.me/submissions/b9b50f76-c3d6-41c9-bcd1-660abeb7793c

import Mathlib
import Definitions.hex_6d.hex_06.Def_SparseReznick_Psatz_Model
open MvPolynomial SparseReznick.Psatz

lemma eval_smul_homog {n j : ℕ} {φ : MvPolynomial (Fin n) ℝ} (hφ : φ.IsHomogeneous j)
    (t : ℝ) (x : Fin n → ℝ) : eval (t • x) φ = t ^ j * eval x φ := by
  simp only [eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have h := hφ (mem_support_iff.mp hd)
  have : ∑ i ∈ d.support, d i = j := by simpa [Finsupp.weight_apply, Finsupp.sum] using h
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow]
  rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, this]; ring

lemma eval_sqNorm {n : ℕ} (x : Fin n → ℝ) :
    eval x (sqNorm Finset.univ) = ∑ i, x i ^ 2 := by simp [sqNorm]

lemma sumSq_pos {n : ℕ} {y : Fin n → ℝ} (hy : y ≠ 0) : 0 < ∑ i, y i ^ 2 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hy
  have hi' : y i ≠ 0 := hi
  exact Finset.sum_pos' (fun i _ => sq_nonneg _) ⟨i, Finset.mem_univ _, by positivity⟩

theorem solution {n : ℕ} (_hn : 0 < n) (d k : ℕ) (hd : 0 < d)
    (q : MvPolynomial (Fin n) ℝ) (hq : q.IsHomogeneous (2 * (d + k))) :
    Continuous (ratForm Finset.univ q k) ∧
      ∀ (t : ℝ) (x : Fin n → ℝ),
        ratForm Finset.univ q k (t • x) =
          t ^ (2 * d) * ratForm Finset.univ q k x := by
  have hs : ∀ (t : ℝ) (x : Fin n → ℝ), ∑ i, (t • x) i ^ 2 = t ^ 2 * ∑ i, x i ^ 2 := fun t x => by
    simp [Finset.mul_sum, mul_pow]
  have hq0 : eval 0 q = 0 := by
    simpa [hd.ne'] using eval_smul_homog hq 0 0
  refine ⟨?_, fun t x => ?_⟩
  · set s : (Fin n → ℝ) → ℝ := fun x => ∑ i, x i ^ 2 with hsdef
    have hsc : Continuous s := by fun_prop
    have hf : ratForm Finset.univ q k = fun x => eval x q / s x ^ k := by
      ext; simp [ratForm, eval_sqNorm, s]
    rw [hf, continuous_iff_continuousAt]
    intro x
    rcases eq_or_ne x 0 with rfl | hx
    · obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : Fin n → ℝ) 1).exists_bound_of_continuousOn
        (f := fun x => eval x q) (continuous_eval q).continuousOn
      have hb : ∀ y, ‖eval y q / s y ^ k‖ ≤ C * s y ^ d := fun y => by
        rcases eq_or_ne y 0 with rfl | hy
        · simp only [hq0, zero_div, norm_zero]
          simp [s, hd.ne']
        have hpos : 0 < s y := sumSq_pos hy
        set r := √(s y) with hr
        have hr0 : 0 < r := Real.sqrt_pos.mpr hpos
        have hr2 : r ^ 2 = s y := Real.sq_sqrt hpos.le
        have hu : ‖r⁻¹ • y‖ ≤ 1 := by
          refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i => ?_
          have : (r⁻¹ * y i) ^ 2 ≤ 1 := by
            calc (r⁻¹ * y i) ^ 2 = y i ^ 2 / s y := by rw [mul_pow, inv_pow, hr2]; ring
              _ ≤ 1 := by
                rw [div_le_one hpos]
                exact Finset.single_le_sum (f := fun i => y i ^ 2) (fun j _ => sq_nonneg _)
                  (Finset.mem_univ i)
          simpa [abs_le_one_iff_mul_self_le_one, ← sq] using this
        have h1 := hC _ (mem_closedBall_zero_iff.mpr hu)
        have h2 : eval y q = s y ^ (d + k) * eval (r⁻¹ • y) q := by
          have := eval_smul_homog hq r (r⁻¹ • y)
          rw [smul_inv_smul₀ hr0.ne'] at this
          rw [this, pow_mul, hr2]
        rw [Real.norm_eq_abs] at h1
        have e3 : |s y ^ (d + k) * eval (r⁻¹ • y) q / s y ^ k| =
            s y ^ d * |eval (r⁻¹ • y) q| := by
          rw [abs_div, abs_mul, abs_of_pos (pow_pos hpos _), abs_of_pos (pow_pos hpos k), pow_add]
          field_simp
        rw [Real.norm_eq_abs, h2, e3, mul_comm C]
        exact mul_le_mul_of_nonneg_left h1 (pow_pos hpos d).le
      have h0 : Filter.Tendsto (fun y => C * s y ^ d) (nhds 0) (nhds 0) :=
        (continuous_const.mul (hsc.pow d)).tendsto' 0 0 (by simp [s, hd.ne'])
      have e0 : eval 0 q / s 0 ^ k = 0 := by rw [hq0, zero_div]
      rw [ContinuousAt, e0]
      exact squeeze_zero_norm hb h0
    · have : s x ≠ 0 := (sumSq_pos hx).ne'
      exact ((continuous_eval q).continuousAt).div (hsc.pow k).continuousAt (pow_ne_zero _ this)
  · simp only [ratForm, eval_sqNorm, eval_smul_homog hq, hs]
    rcases eq_or_ne t 0 with rfl | ht
    · simp [hd.ne']
    · have h0 : t ^ (2 * k) ≠ 0 := pow_ne_zero _ ht
      rw [mul_pow, ← pow_mul, show 2 * (d + k) = 2 * d + 2 * k by ring, pow_add]
      by_cases hz : (∑ i, x i ^ 2) ^ k = 0
      · simp [hz]
      · field_simp

