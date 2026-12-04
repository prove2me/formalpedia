-- Prove2me | solution 1 for TrustIPM.lemma_6
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-04T16:25:04.125276+00:00
-- url     : https://prove2.me/submissions/07e19f1e-f284-46f2-9503-6ded1971a6e1

import Mathlib
import Definitions.hex_07.hex_ad.Def_TrustIPM_barrier
import Theorems.hex_3d.hex_d4.Thm_TrustIPM_taylor_eq_4

open TrustIPM

private lemma norm2_eq_euclid {m : ℕ} (u : Fin m → ℝ) :
    norm2 u = ‖(WithLp.toLp 2 u : EuclideanSpace ℝ (Fin m))‖ := by
  rw [norm2, EuclideanSpace.norm_eq]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  simp [Real.norm_eq_abs, sq_abs]

private lemma norm2_add_le {m : ℕ} (u v : Fin m → ℝ) :
    norm2 (fun i => u i + v i) ≤ norm2 u + norm2 v := by
  rw [norm2_eq_euclid, norm2_eq_euclid, norm2_eq_euclid]
  exact norm_add_le (WithLp.toLp 2 u) (WithLp.toLp 2 v)

private lemma norm2_neg {m : ℕ} (u : Fin m → ℝ) :
    norm2 (fun i => -u i) = norm2 u := by
  simp [norm2]

private lemma norm2_mono {m : ℕ} (u v : Fin m → ℝ) (h : ∀ i, |u i| ≤ v i) :
    norm2 u ≤ norm2 v := by
  unfold norm2
  apply Real.sqrt_le_sqrt
  apply Finset.sum_le_sum
  intro i _
  have h1 : (u i) ^ 2 = |u i| ^ 2 := (sq_abs (u i)).symm
  rw [h1]
  exact pow_le_pow_left₀ (abs_nonneg _) (h i) 2

private lemma norm2_const_mul {m : ℕ} (c : ℝ) (hc : 0 ≤ c) (u : Fin m → ℝ) :
    norm2 (fun i => c * u i) = c * norm2 u := by
  unfold norm2
  have hsum : ∑ i : Fin m, (c * u i) ^ 2 = c ^ 2 * ∑ i : Fin m, (u i) ^ 2 := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _; ring
  rw [hsum, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc]

private lemma norm2_mul_le {m : ℕ} (u v : Fin m → ℝ) :
    norm2 (fun i => u i * v i) ≤ norm2 u * norm2 v := by
  unfold norm2
  rw [← Real.sqrt_mul (Finset.sum_nonneg (fun i _ => sq_nonneg (u i)))]
  apply Real.sqrt_le_sqrt
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  rw [mul_pow]
  have hle : (v i) ^ 2 ≤ ∑ j : Fin m, (v j) ^ 2 :=
    Finset.single_le_sum (fun j _ => sq_nonneg (v j)) (Finset.mem_univ i)
  exact mul_le_mul_of_nonneg_left hle (sq_nonneg (u i))

private lemma abs_le_normInf {m : ℕ} (u : Fin m → ℝ) (i : Fin m) :
    |u i| ≤ normInf u := by
  unfold normInf
  exact le_ciSup (Set.finite_range (fun j => |u j|)).bddAbove i

private lemma normInf_nonneg {m : ℕ} (hm : 0 < m) (u : Fin m → ℝ) :
    0 ≤ normInf u :=
  le_trans (abs_nonneg (u ⟨0, hm⟩)) (abs_le_normInf u ⟨0, hm⟩)

private lemma dir_deriv_eq {n : ℕ} (w : E n → ℝ) (hw : Differentiable ℝ w) (x v : E n) (θ : ℝ) :
    deriv (fun t : ℝ => w (x + t • v)) θ = fderiv ℝ w (x + θ • v) v := by
  have hline : HasDerivAt (fun t : ℝ => x + t • v) v θ := by
    simpa using (hasDerivAt_const θ x).fun_add ((hasDerivAt_id θ).smul_const v)
  have hcomp : HasDerivAt (fun t : ℝ => w (x + t • v)) (fderiv ℝ w (x + θ • v) v) θ :=
    (hw (x + θ • v)).hasFDerivAt.comp_hasDerivAt θ hline
  exact hcomp.deriv

private lemma taylor1_dir {n m : ℕ} (a : Fin m → E n → ℝ) (w : E n → ℝ) (L₁ : ℝ)
    (hL₁ : 0 < L₁) (hw : ThriceDifferentiable w) (hlip : HasLipDerivOnDir 1 L₁ w (feasibleSet a))
    (x xp : E n) (hseg : segment ℝ x xp ⊆ feasibleSet a) :
    |w xp - w x - fderiv ℝ w x (xp - x)| ≤ L₁ / 2 * ‖xp - x‖ ^ 2 := by
  by_cases hxeq : xp = x
  · subst hxeq
    simp [sub_self, map_zero, norm_zero]
  · set d := xp - x
    set r := ‖d‖
    have hr : 0 < r := norm_pos_iff.mpr (sub_ne_zero.mpr hxeq)
    set v : E n := r⁻¹ • d
    have hv_norm : ‖v‖ = 1 := by
      simp [v, norm_smul, inv_mul_cancel₀ (ne_of_gt hr), r]
    let g : ℝ → ℝ := fun θ => w (x + θ • v)
    have hx_mem : x ∈ feasibleSet a := hseg (left_mem_segment ℝ x xp)
    have hg0 : g 0 = w x := by simp [g]
    have hgr : g r = w xp := by
      have hrv : r • v = d := by
        simp [v, smul_smul, mul_inv_cancel₀ (ne_of_gt hr)]
      simp [g, hrv, d]
    have hgd0 : r * deriv g 0 = fderiv ℝ w x d := by
      rw [dir_deriv_eq w hw.1 x v 0]
      simp only [zero_smul, add_zero]
      rw [← smul_eq_mul, ← map_smul]
      congr 1
      simp [v, smul_smul, mul_inv_cancel₀ (ne_of_gt hr)]
    have hdiff : ∀ k ≤ 1, Differentiable ℝ (iteratedDeriv k g) := by
      intro k hk
      interval_cases k
      · rw [iteratedDeriv_zero]
        exact hw.1.comp ((differentiable_const x).add (differentiable_id.smul_const v))
      · rw [iteratedDeriv_one]
        have heq : deriv g = fun θ => fderiv ℝ w (x + θ • v) v := by
          ext θ; exact dir_deriv_eq w hw.1 x v θ
        rw [heq]
        exact (ContinuousLinearMap.apply ℝ ℝ v).differentiable.comp
          (hw.2.1.comp ((differentiable_const x).add (differentiable_id.smul_const v)))
    have hsub : Set.uIcc 0 r ⊆ {θ : ℝ | x + θ • v ∈ feasibleSet a} := by
      intro θ hθ
      rw [Set.uIcc_of_le (le_of_lt hr)] at hθ
      have hmem : x + θ • v ∈ segment ℝ x xp := by
        refine ⟨1 - θ / r, θ / r, ?_, ?_, ?_, ?_⟩
        · have : θ / r ≤ 1 := (div_le_one hr).mpr hθ.2
          linarith
        · exact div_nonneg hθ.1 (le_of_lt hr)
        · ring
        · have h1 : (1 - θ / r) • x + (θ / r) • xp = x + (θ / r) • d := by
            simp only [d, sub_smul, one_smul, smul_sub]
            abel
          rw [h1]
          congr 1
          simp [v, smul_smul, div_eq_mul_inv]
      exact hseg hmem
    have hlip_g : HasLipDerivOn 1 L₁ g (Set.uIcc 0 r) := by
      have hdir := hlip x hx_mem v (le_of_eq hv_norm)
      intro θ₁ θ₂ hle hIcc
      exact hdir θ₁ θ₂ hle (hIcc.trans hsub)
    have htay := TrustIPM.taylor_eq_4 g 1 L₁ r hL₁ hdiff hlip_g 0 (by omega)
    simp only [Nat.sub_zero, Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero,
      one_mul, iteratedDeriv_zero, Nat.factorial_zero, Nat.cast_one, div_one, pow_one,
      iteratedDeriv_one, Nat.factorial_one, abs_of_pos hr] at htay
    rw [hg0, hgr, hgd0] at htay
    have hfac2 : ((1 + 1 : ℕ).factorial : ℝ) = 2 := by norm_num
    rw [hfac2] at htay
    have heq : w xp - w x - fderiv ℝ w x d = -(w x + fderiv ℝ w x d - w xp) := by ring
    rw [heq, abs_neg]
    linarith

theorem solution {n m : ℕ} (hn : 0 < n) (hm : 0 < m) (f : E n → ℝ) (a : Fin m → E n → ℝ)
    (L₁ L₂ μ : ℝ) (x xp : E n) (y yp : Fin m → ℝ) (hA1 : Assumption1 f a L₁ L₂) (hμ : 0 < μ)
    (hseg : segment ℝ x xp ⊆ feasibleSet a) (hy : ∀ i, y i ≠ 0)
    (hcent : ∀ i, a i x * y i + a i x * (yp i - y i) + y i * jac a x (xp - x) i = μ) :
    norm2 (fun i => (yp i - y i) / y i) ≤
        norm2 (scaledSlackDir a x (xp - x)) + norm2 (fun i => μ / (a i x * y i) - 1) ∧
      norm2 (fun i => yp i * a i xp - μ) ≤
        normInf (fun i => a i x * y i) * norm2 (scaledSlackDir a x (xp - x)) *
            norm2 (fun i => (yp i - y i) / y i) +
          L₁ / 2 * norm2 y * (1 + norm2 (fun i => (yp i - y i) / y i)) * ‖xp - x‖ ^ 2 ∧
      (normInf (fun i => yp i * a i xp - μ) < μ → normInf (fun i => (yp i - y i) / y i) ≤ 1 →
        (∀ i, 0 < a i xp) ∧ ∀ i, 0 < yp i) := by
  have hx_mem : x ∈ feasibleSet a := hseg (left_mem_segment ℝ x xp)
  have hxp_mem : xp ∈ feasibleSet a := hseg (right_mem_segment ℝ x xp)
  have h1 : norm2 (fun i => (yp i - y i) / y i) ≤
      norm2 (scaledSlackDir a x (xp - x)) + norm2 (fun i => μ / (a i x * y i) - 1) := by
    have heq : (fun i => (yp i - y i) / y i) =
        (fun i => -(scaledSlackDir a x (xp - x) i) + (μ / (a i x * y i) - 1)) := by
      ext i
      have ha : a i x ≠ 0 := ne_of_gt (hx_mem i)
      have hyi : y i ≠ 0 := hy i
      have hc := hcent i
      unfold scaledSlackDir
      field_simp [ha, hyi]
      linarith
    rw [heq]
    calc norm2 (fun i => -scaledSlackDir a x (xp - x) i + (μ / (a i x * y i) - 1))
        ≤ norm2 (fun i => -scaledSlackDir a x (xp - x) i) +
            norm2 (fun i => μ / (a i x * y i) - 1) := norm2_add_le _ _
      _ = norm2 (scaledSlackDir a x (xp - x)) + norm2 (fun i => μ / (a i x * y i) - 1) := by
            rw [norm2_neg]
  have h2 : norm2 (fun i => yp i * a i xp - μ) ≤
      normInf (fun i => a i x * y i) * norm2 (scaledSlackDir a x (xp - x)) *
          norm2 (fun i => (yp i - y i) / y i) +
        L₁ / 2 * norm2 y * (1 + norm2 (fun i => (yp i - y i) / y i)) * ‖xp - x‖ ^ 2 := by
    have htay : ∀ i, |a i xp - a i x - jac a x (xp - x) i| ≤ L₁ / 2 * ‖xp - x‖ ^ 2 := by
      intro i
      exact taylor1_dir a (a i) L₁ hA1.1 (hA1.2.2.2.1 i) (hA1.2.2.2.2.2.2 i).1 x xp hseg
    have hpt : ∀ i, |yp i * a i xp - μ| ≤
        normInf (fun j => a j x * y j) *
            (|scaledSlackDir a x (xp - x) i| * |(yp i - y i) / y i|) +
          (L₁ / 2 * ‖xp - x‖ ^ 2) * (|y i| + |y i| * |(yp i - y i) / y i|) := by
      intro i
      have ha : a i x ≠ 0 := ne_of_gt (hx_mem i)
      have hyi : y i ≠ 0 := hy i
      have hid : yp i * a i xp - μ =
          jac a x (xp - x) i * (yp i - y i) + yp i * (a i xp - a i x - jac a x (xp - x) i) := by
        have hc := hcent i
        linarith
      rw [hid]
      have htri := abs_add_le (jac a x (xp - x) i * (yp i - y i))
        (yp i * (a i xp - a i x - jac a x (xp - x) i))
      have hterm1 : |jac a x (xp - x) i * (yp i - y i)| ≤
          normInf (fun j => a j x * y j) *
            (|scaledSlackDir a x (xp - x) i| * |(yp i - y i) / y i|) := by
        have hfac : jac a x (xp - x) i * (yp i - y i) =
            (a i x * y i) * (scaledSlackDir a x (xp - x) i * ((yp i - y i) / y i)) := by
          unfold scaledSlackDir
          field_simp [ha, hyi]
        rw [hfac, abs_mul, abs_mul (scaledSlackDir a x (xp - x) i)]
        exact mul_le_mul_of_nonneg_right (abs_le_normInf (fun j => a j x * y j) i)
          (mul_nonneg (abs_nonneg _) (abs_nonneg _))
      have hterm2 : |yp i * (a i xp - a i x - jac a x (xp - x) i)| ≤
          (L₁ / 2 * ‖xp - x‖ ^ 2) * (|y i| + |y i| * |(yp i - y i) / y i|) := by
        rw [abs_mul]
        have hyp : |yp i| ≤ |y i| + |y i| * |(yp i - y i) / y i| := by
          have hyrew : yp i = y i + y i * ((yp i - y i) / y i) := by
            field_simp [hyi]; ring
          calc |yp i| = |y i + y i * ((yp i - y i) / y i)| := congrArg abs hyrew
            _ ≤ |y i| + |y i * ((yp i - y i) / y i)| := abs_add_le _ _
            _ = |y i| + |y i| * |(yp i - y i) / y i| := by rw [abs_mul]
        have hmul1 : |yp i| * |a i xp - a i x - jac a x (xp - x) i| ≤
            |yp i| * (L₁ / 2 * ‖xp - x‖ ^ 2) :=
          mul_le_mul_of_nonneg_left (htay i) (abs_nonneg _)
        have hmul2 : |yp i| * (L₁ / 2 * ‖xp - x‖ ^ 2) ≤
            (|y i| + |y i| * |(yp i - y i) / y i|) * (L₁ / 2 * ‖xp - x‖ ^ 2) :=
          mul_le_mul_of_nonneg_right hyp (by positivity [hA1.1])
        linarith
      linarith
    have hnorm := norm2_mono (fun i => yp i * a i xp - μ) _ hpt
    have hadd1 := norm2_add_le
      (fun i => normInf (fun j => a j x * y j) *
        (|scaledSlackDir a x (xp - x) i| * |(yp i - y i) / y i|))
      (fun i => (L₁ / 2 * ‖xp - x‖ ^ 2) * (|y i| + |y i| * |(yp i - y i) / y i|))
    have hc1 : norm2 (fun i => normInf (fun j => a j x * y j) *
        (|scaledSlackDir a x (xp - x) i| * |(yp i - y i) / y i|)) ≤
        normInf (fun j => a j x * y j) * norm2 (scaledSlackDir a x (xp - x)) *
          norm2 (fun i => (yp i - y i) / y i) := by
      rw [norm2_const_mul _ (normInf_nonneg hm _)]
      have hmul := norm2_mul_le (fun i => |scaledSlackDir a x (xp - x) i|)
        (fun i => |(yp i - y i) / y i|)
      have ha1 : norm2 (fun i => |scaledSlackDir a x (xp - x) i|) =
          norm2 (scaledSlackDir a x (xp - x)) := by simp [norm2, sq_abs]
      have ha2 : norm2 (fun i => |(yp i - y i) / y i|) = norm2 (fun i => (yp i - y i) / y i) := by
        simp [norm2, sq_abs]
      rw [ha1, ha2] at hmul
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hmul (normInf_nonneg hm _)
    have hc2 : norm2 (fun i => (L₁ / 2 * ‖xp - x‖ ^ 2) * (|y i| + |y i| * |(yp i - y i) / y i|)) ≤
        L₁ / 2 * norm2 y * (1 + norm2 (fun i => (yp i - y i) / y i)) * ‖xp - x‖ ^ 2 := by
      have hcoef : 0 ≤ L₁ / 2 * ‖xp - x‖ ^ 2 := by positivity [hA1.1]
      rw [norm2_const_mul _ hcoef]
      have hadd2 := norm2_add_le (fun i => |y i|) (fun i => |y i| * |(yp i - y i) / y i|)
      have hmul2 := norm2_mul_le (fun i => |y i|) (fun i => |(yp i - y i) / y i|)
      have hy_abs : norm2 (fun i => |y i|) = norm2 y := by simp [norm2, sq_abs]
      have hdy_abs : norm2 (fun i => |(yp i - y i) / y i|) =
          norm2 (fun i => (yp i - y i) / y i) := by simp [norm2, sq_abs]
      rw [hy_abs] at hadd2
      rw [hy_abs, hdy_abs] at hmul2
      have hsum : norm2 (fun i => |y i| + |y i| * |(yp i - y i) / y i|) ≤
          norm2 y * (1 + norm2 (fun i => (yp i - y i) / y i)) := by linarith
      have hscaled := mul_le_mul_of_nonneg_left hsum hcoef
      linarith
    linarith
  have h3 : normInf (fun i => yp i * a i xp - μ) < μ → normInf (fun i => (yp i - y i) / y i) ≤ 1 →
      (∀ i, 0 < a i xp) ∧ ∀ i, 0 < yp i := by
    intro hinf _
    refine ⟨hxp_mem, ?_⟩
    intro i
    have hlt : |yp i * a i xp - μ| < μ :=
      lt_of_le_of_lt (abs_le_normInf (fun j => yp j * a j xp - μ) i) hinf
    have hpos : 0 < yp i * a i xp := by linarith [(abs_lt.mp hlt).1]
    exact pos_of_mul_pos_left hpos (le_of_lt (hxp_mem i))
  exact ⟨h1, h2, h3⟩
