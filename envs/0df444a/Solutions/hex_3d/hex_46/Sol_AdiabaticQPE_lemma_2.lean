-- Prove2me | solution 1 for AdiabaticQPE.lemma_2
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T06:49:55.605685+00:00
-- url     : https://prove2.me/submissions/4536a7d7-c946-4139-abdd-e5722f5ca339

import Mathlib
import Definitions.hex_3a.hex_14.Def_AdiabaticQPE_Basic

open scoped ContDiff

open AdiabaticQPE

namespace L2aux

lemma norm_one_add_pow_sub_one_le (ξ : ℂ) (k : ℕ) :
    ‖(1 + ξ) ^ k - 1‖ ≤ (1 + ‖ξ‖) ^ k - 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 : (1 + ξ) ^ (k + 1) - 1 = (1 + ξ) * ((1 + ξ) ^ k - 1) + ξ := by ring
    have hn : ‖1 + ξ‖ ≤ 1 + ‖ξ‖ := by
      calc ‖1 + ξ‖ ≤ ‖(1:ℂ)‖ + ‖ξ‖ := norm_add_le _ _
        _ = 1 + ‖ξ‖ := by simp
    rw [h1]
    calc ‖(1 + ξ) * ((1 + ξ) ^ k - 1) + ξ‖
        ≤ ‖(1 + ξ) * ((1 + ξ) ^ k - 1)‖ + ‖ξ‖ := norm_add_le _ _
      _ = ‖1 + ξ‖ * ‖(1 + ξ) ^ k - 1‖ + ‖ξ‖ := by rw [norm_mul]
      _ ≤ (1 + ‖ξ‖) * ((1 + ‖ξ‖) ^ k - 1) + ‖ξ‖ := by
          have := mul_le_mul hn ih (norm_nonneg _) (by positivity)
          linarith
      _ = (1 + ‖ξ‖) ^ (k + 1) - 1 := by ring

lemma exp_le_one_add_two_mul {s : ℝ} (hs0 : 0 ≤ s) (hs : s ≤ 1 / 2) :
    Real.exp s ≤ 1 + 2 * s := by
  have h1 : 1 - s ≤ Real.exp (-s) := by linarith [Real.add_one_le_exp (-s)]
  have h2 : Real.exp s * Real.exp (-s) = 1 := by rw [← Real.exp_add]; simp
  have h3 : Real.exp s * (1 - s) ≤ 1 := by
    calc Real.exp s * (1 - s) ≤ Real.exp s * Real.exp (-s) :=
          mul_le_mul_of_nonneg_left h1 (Real.exp_pos s).le
      _ = 1 := h2
  nlinarith [mul_nonneg hs0 (by linarith : (0:ℝ) ≤ 1 - 2 * s), Real.exp_pos s]

lemma norm_pow_sub_pow_le_aux (x : ℝ) (hx : 0 < x) (η : ℂ) (k : ℕ)
    (hk : (k : ℝ) * ‖η‖ ≤ x / 2) :
    ‖((x : ℂ) + η) ^ k - (x : ℂ) ^ k‖ ≤ 2 * k * x ^ k * (‖η‖ / x) := by
  set ξ : ℂ := η / x with hξdef
  have hxC : (x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
  have hξ : ‖ξ‖ = ‖η‖ / x := by
    rw [hξdef, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx]
  have e0 : (x : ℂ) + η = x * (1 + ξ) := by
    rw [hξdef, mul_add, mul_one, mul_div_cancel₀ _ hxC]
  have e1 : ((x : ℂ) + η) ^ k - (x : ℂ) ^ k = (x : ℂ) ^ k * ((1 + ξ) ^ k - 1) := by
    rw [e0, mul_pow]; ring
  rw [e1, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx]
  have h2 := norm_one_add_pow_sub_one_le ξ k
  have hkξ : (k : ℝ) * ‖ξ‖ ≤ 1 / 2 := by
    rw [hξ, ← mul_div_assoc, div_le_iff₀ hx]; linarith
  have ht : (1 + ‖ξ‖) ^ k ≤ 1 + 2 * (k * ‖ξ‖) := by
    calc (1 + ‖ξ‖) ^ k ≤ (Real.exp ‖ξ‖) ^ k := by
          gcongr
          linarith [Real.add_one_le_exp ‖ξ‖]
      _ = Real.exp (k * ‖ξ‖) := by rw [Real.exp_nat_mul]
      _ ≤ 1 + 2 * (k * ‖ξ‖) := exp_le_one_add_two_mul (by positivity) hkξ
  calc x ^ k * ‖(1 + ξ) ^ k - 1‖ ≤ x ^ k * (2 * (k * ‖ξ‖)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity); linarith
    _ = 2 * k * x ^ k * (‖η‖ / x) := by rw [hξ]; ring

/-- Step B: perturbation of `1/z^k`. -/
lemma norm_inv_pow_sub_le (x : ℝ) (hx : 0 < x) (η : ℂ) (k : ℕ)
    (hη : 16 * (k : ℝ) * ‖η‖ ≤ x) :
    ‖(((x : ℂ) + η) ^ k)⁻¹ - ((x : ℂ) ^ k)⁻¹‖ ≤ 3 * k * (‖η‖ / x) / x ^ k := by
  have hA := norm_pow_sub_pow_le_aux x hx η k (by nlinarith [norm_nonneg η])
  have hxk : 0 < x ^ k := pow_pos hx k
  have hrat : (k : ℝ) * (‖η‖ / x) ≤ 1 / 16 := by
    rw [← mul_div_assoc, div_le_iff₀ hx]; linarith
  have hB : ‖((x : ℂ) + η) ^ k - (x : ℂ) ^ k‖ ≤ x ^ k / 8 := by
    calc _ ≤ 2 * k * x ^ k * (‖η‖ / x) := hA
      _ = 2 * x ^ k * (k * (‖η‖ / x)) := by ring
      _ ≤ 2 * x ^ k * (1 / 16) := by gcongr
      _ = x ^ k / 8 := by ring
  have hnx : ‖(x : ℂ) ^ k‖ = x ^ k := by
    rw [norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx]
  have hz : 7 / 8 * x ^ k ≤ ‖((x : ℂ) + η) ^ k‖ := by
    have := norm_sub_norm_le (((x : ℂ) + η) ^ k) ((x : ℂ) ^ k)
    have h2 : ‖(x : ℂ) ^ k‖ - ‖((x : ℂ) + η) ^ k‖ ≤ ‖((x : ℂ) + η) ^ k - (x : ℂ) ^ k‖ := by
      rw [norm_sub_rev (((x : ℂ) + η) ^ k)]
      exact norm_sub_norm_le _ _
    rw [hnx] at h2
    linarith
  have hzpos : 0 < ‖((x : ℂ) + η) ^ k‖ := by linarith
  have hz0 : ((x : ℂ) + η) ^ k ≠ 0 := norm_pos_iff.mp hzpos
  have hx0 : (x : ℂ) ^ k ≠ 0 := pow_ne_zero _ (by exact_mod_cast hx.ne')
  have e : (((x : ℂ) + η) ^ k)⁻¹ - ((x : ℂ) ^ k)⁻¹ =
      ((x : ℂ) ^ k - ((x : ℂ) + η) ^ k) / (((x : ℂ) + η) ^ k * (x : ℂ) ^ k) := by
    field_simp
  rw [e, norm_div, norm_mul, hnx, norm_sub_rev]
  rw [div_le_iff₀ (by positivity)]
  calc ‖((x : ℂ) + η) ^ k - (x : ℂ) ^ k‖ ≤ 2 * k * x ^ k * (‖η‖ / x) := hA
    _ ≤ 3 * k * (‖η‖ / x) / x ^ k * (7 / 8 * x ^ k * x ^ k) := by
        have : 3 * k * (‖η‖ / x) / x ^ k * (7 / 8 * x ^ k * x ^ k)
            = (21 / 8) * k * x ^ k * (‖η‖ / x) := by
          field_simp
          ring
        rw [this]
        have : 0 ≤ (k : ℝ) * x ^ k * (‖η‖ / x) := by positivity
        nlinarith
    _ ≤ 3 * k * (‖η‖ / x) / x ^ k * (‖((x : ℂ) + η) ^ k‖ * x ^ k) := by
        gcongr

/-- Step C. -/
lemma re_exp_ge (X : ℝ) (Z : ℂ) (h : ‖Z - X‖ ≤ 1 / 4) :
    Real.exp X / 2 ≤ (Complex.exp Z).re := by
  have h1 := Complex.norm_exp_sub_one_le (x := Z - X) (by linarith)
  have hZ : Complex.exp Z = Complex.exp X * Complex.exp (Z - X) := by
    rw [← Complex.exp_add]; ring_nf
  have hre : (Complex.exp Z).re = Real.exp X * (Complex.exp (Z - X)).re := by
    rw [hZ, ← Complex.ofReal_exp, Complex.re_ofReal_mul]
  have h2 : 1 / 2 ≤ (Complex.exp (Z - X)).re := by
    have h3 := Complex.abs_re_le_norm (Complex.exp (Z - X) - 1)
    have h4 : (Complex.exp (Z - X) - 1).re = (Complex.exp (Z - X)).re - 1 := by simp
    rw [h4] at h3
    have := abs_le.mp (h3.trans h1)
    linarith [this.1]
  rw [hre]
  have := Real.exp_pos X
  nlinarith

/-- Combined: lower bound on `Re exp((x+η)^{-k})`. -/
lemma re_exp_inv_pow_ge (k : ℕ) (hk : 1 ≤ k) (d x : ℝ) (hd : 0 < d) (hd1 : d ≤ 1) (hdx : d ≤ x)
    (η : ℂ) (hη : ‖η‖ ≤ d ^ (k + 1) / (16 * k)) :
    Real.exp ((x ^ k)⁻¹) / 2 ≤ (Complex.exp ((((x : ℂ) + η) ^ k)⁻¹)).re := by
  have hx : 0 < x := lt_of_lt_of_le hd hdx
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hdk1 : d ^ (k + 1) ≤ d := by
    calc d ^ (k + 1) ≤ d ^ 1 := pow_le_pow_of_le_one hd.le hd1 (by omega)
      _ = d := pow_one d
  have h16 : 16 * (k : ℝ) * ‖η‖ ≤ d ^ (k + 1) := by
    rw [le_div_iff₀ (by positivity)] at hη; linarith
  have hB := norm_inv_pow_sub_le x hx η k (by linarith)
  apply re_exp_ge
  have e : ((((x : ℂ) + η) ^ k)⁻¹ - (((x ^ k)⁻¹ : ℝ) : ℂ)) =
      (((x : ℂ) + η) ^ k)⁻¹ - ((x : ℂ) ^ k)⁻¹ := by push_cast; ring
  rw [e]
  refine hB.trans ?_
  -- 3 k (‖η‖/x) / x^k ≤ 3/16 (d/x)^(k+1) ≤ 1/4
  have hxk : 0 < x ^ k := pow_pos hx k
  rw [div_le_iff₀ hxk]
  have h1 : 3 * k * (‖η‖ / x) = 3 * (16 * k * ‖η‖) / (16 * x) := by field_simp
  rw [h1, div_le_iff₀ (by positivity)]
  have hdk : d ^ (k + 1) ≤ x ^ (k + 1) := pow_le_pow_left₀ hd.le hdx _
  have : x ^ (k + 1) = x ^ k * x := pow_succ x k
  nlinarith

end L2aux

namespace L2aux

/-- `h_k(x) = E(E(x^k))`, `E = expNegInvGlue`; for `x > 0` it equals `exp(-exp(x^{-k}))`. -/
noncomputable def hk (k : ℕ) (x : ℝ) : ℝ := expNegInvGlue (expNegInvGlue (x ^ k))

/-- The bump `g_k(u) = h_k(u - 1/4) h_k(3/4 - u)`. -/
noncomputable def gk (k : ℕ) (u : ℝ) : ℝ := hk k (u - 1 / 4) * hk k (3 / 4 - u)

/-- Holomorphic extension of `g_k` to `ℂ \ {1/4, 3/4}`. -/
noncomputable def Gk (k : ℕ) (w : ℂ) : ℂ :=
  Complex.exp (-Complex.exp (((w - 1 / 4) ^ k)⁻¹)) *
    Complex.exp (-Complex.exp (((3 / 4 - w) ^ k)⁻¹))

lemma hk_of_pos (k : ℕ) {x : ℝ} (hx : 0 < x) :
    hk k x = Real.exp (-Real.exp ((x ^ k)⁻¹)) := by
  have hxk : 0 < x ^ k := pow_pos hx k
  have h1 : expNegInvGlue (x ^ k) = Real.exp (-(x ^ k)⁻¹) := by
    simp [expNegInvGlue, not_le.mpr hxk]
  have h2 : 0 < Real.exp (-(x ^ k)⁻¹) := Real.exp_pos _
  unfold hk
  rw [h1]
  simp only [expNegInvGlue, not_le.mpr h2, if_false]
  rw [← Real.exp_neg, neg_neg]

lemma hk_of_nonpos {k : ℕ} (hodd : Odd k) {x : ℝ} (hx : x ≤ 0) : hk k x = 0 := by
  unfold L2aux.hk
  rw [expNegInvGlue.zero_of_nonpos (Odd.pow_nonpos hodd hx), expNegInvGlue.zero]

lemma hk_pos (k : ℕ) {x : ℝ} (hx : 0 < x) : 0 < hk k x := by
  rw [hk_of_pos k hx]; exact Real.exp_pos _

lemma hk_nonneg (k : ℕ) (x : ℝ) : 0 ≤ hk k x := expNegInvGlue.nonneg _

lemma E_le_one (y : ℝ) : expNegInvGlue y ≤ 1 := by
  rcases le_or_gt y 0 with h | h
  · rw [expNegInvGlue.zero_of_nonpos h]; norm_num
  · have e : expNegInvGlue y = Real.exp (-y⁻¹) := by simp [expNegInvGlue, not_le.mpr h]
    rw [e, Real.exp_le_one_iff]
    have := inv_pos.mpr h
    linarith

lemma hk_le_one (k : ℕ) (x : ℝ) : hk k x ≤ 1 := E_le_one _

lemma gk_contDiff (k : ℕ) : ContDiff ℝ ∞ (gk k) := by
  have hE : ContDiff ℝ ∞ expNegInvGlue := expNegInvGlue.contDiff (n := ⊤)
  unfold gk hk
  apply ContDiff.mul
  · exact hE.comp (hE.comp ((contDiff_id.sub contDiff_const).pow k))
  · exact hE.comp (hE.comp ((contDiff_const.sub contDiff_id).pow k))

lemma gk_nonneg (k : ℕ) (u : ℝ) : 0 ≤ gk k u :=
  mul_nonneg (hk_nonneg k _) (hk_nonneg k _)

lemma gk_le_one (k : ℕ) (u : ℝ) : gk k u ≤ 1 := by
  unfold gk
  have := hk_le_one k (u - 1/4)
  have := hk_le_one k (3/4 - u)
  have := hk_nonneg k (u - 1/4)
  have := hk_nonneg k (3/4 - u)
  nlinarith

lemma gk_pos (k : ℕ) {u : ℝ} (hu : u ∈ Set.Ioo (1 / 4 : ℝ) (3 / 4)) : 0 < gk k u :=
  mul_pos (hk_pos k (by linarith [hu.1])) (hk_pos k (by linarith [hu.2]))

lemma gk_zero_left {k : ℕ} (hodd : Odd k) {u : ℝ} (hu : u ≤ 1 / 4) : gk k u = 0 := by
  unfold gk; rw [hk_of_nonpos hodd (by linarith), zero_mul]

lemma gk_zero_right {k : ℕ} (hodd : Odd k) {u : ℝ} (hu : 3 / 4 ≤ u) : gk k u = 0 := by
  unfold gk; rw [hk_of_nonpos hodd (x := 3 / 4 - u) (by linarith), mul_zero]

lemma Gk_ofReal (k : ℕ) {u : ℝ} (hu : u ∈ Set.Ioo (1 / 4 : ℝ) (3 / 4)) :
    Gk k (u : ℂ) = ((gk k u : ℝ) : ℂ) := by
  unfold Gk gk
  rw [hk_of_pos k (by linarith [hu.1] : (0:ℝ) < u - 1/4),
    hk_of_pos k (by linarith [hu.2] : (0:ℝ) < 3/4 - u)]
  push_cast
  ring_nf

lemma gk_eq_re (k : ℕ) {u : ℝ} (hu : u ∈ Set.Ioo (1 / 4 : ℝ) (3 / 4)) :
    gk k u = (Gk k (u : ℂ)).re := by
  rw [Gk_ofReal k hu, Complex.ofReal_re]

lemma Gk_differentiableAt (k : ℕ) {w : ℂ} (h1 : w ≠ 1 / 4) (h2 : w ≠ 3 / 4) :
    DifferentiableAt ℂ (Gk k) w := by
  have hw1 : (w - 1 / 4) ^ k ≠ 0 := pow_ne_zero _ (sub_ne_zero.mpr h1)
  have hw2 : (3 / 4 - w) ^ k ≠ 0 := pow_ne_zero _ (sub_ne_zero.mpr (Ne.symm h2))
  have p1 : DifferentiableAt ℂ (fun z : ℂ => (z - 1 / 4) ^ k) w := by fun_prop
  have p2 : DifferentiableAt ℂ (fun z : ℂ => (3 / 4 - z) ^ k) w := by fun_prop
  have d1 : DifferentiableAt ℂ (fun z : ℂ => Complex.exp (-Complex.exp (((z - 1 / 4) ^ k)⁻¹))) w :=
    ((p1.inv hw1).cexp.neg).cexp
  have d2 : DifferentiableAt ℂ (fun z : ℂ => Complex.exp (-Complex.exp (((3 / 4 - z) ^ k)⁻¹))) w :=
    ((p2.inv hw2).cexp.neg).cexp
  exact d1.mul d2

lemma Gk_analyticAt (k : ℕ) {w : ℂ} (h1 : w ≠ 1 / 4) (h2 : w ≠ 3 / 4) :
    AnalyticAt ℂ (Gk k) w := by
  have hopen : IsOpen {z : ℂ | z ≠ 1 / 4 ∧ z ≠ 3 / 4} :=
    (isOpen_ne.inter isOpen_ne)
  have hd : DifferentiableOn ℂ (Gk k) {z : ℂ | z ≠ 1 / 4 ∧ z ≠ 3 / 4} :=
    fun z hz => (Gk_differentiableAt k hz.1 hz.2).differentiableWithinAt
  exact hd.analyticAt (hopen.mem_nhds ⟨h1, h2⟩)

/-- Real derivatives of `Re ∘ G ∘ ofReal` are real parts of complex derivatives. -/
lemma iteratedDeriv_eq_re (G : ℂ → ℂ) (g : ℝ → ℝ) (U : Set ℝ) (hU : IsOpen U)
    (hG : ∀ x ∈ U, AnalyticAt ℂ G (x : ℂ)) (hg : ∀ x ∈ U, g x = (G x).re) :
    ∀ n : ℕ, ∀ x ∈ U, iteratedDeriv n g x = (iteratedDeriv n G x).re := by
  intro n
  induction n with
  | zero => intro x hx; simp [hg x hx]
  | succ n ih =>
    intro x hx
    rw [iteratedDeriv_succ, iteratedDeriv_succ]
    have hev : iteratedDeriv n g =ᶠ[nhds x] fun y : ℝ => (iteratedDeriv n G (y : ℂ)).re := by
      filter_upwards [hU.mem_nhds hx] with y hy
      exact ih y hy
    rw [hev.deriv_eq]
    have hdiff : DifferentiableAt ℂ (iteratedDeriv n G) (x : ℂ) := by
      rw [iteratedDeriv_eq_iterate]
      exact ((hG x hx).iterated_deriv n).differentiableAt
    exact (hdiff.hasDerivAt.real_of_complex).deriv

end L2aux

namespace L2aux

lemma Gk_sphere_bound (k : ℕ) (hk : 1 ≤ k) {u : ℝ} (hu : u ∈ Set.Ioo (1 / 4 : ℝ) (3 / 4))
    (w : ℂ) (hw : ‖w - u‖ ≤ (min (u - 1 / 4) (3 / 4 - u)) ^ (k + 1) / (16 * k)) :
    ‖Gk k w‖ ≤ Real.exp (-(Real.exp (((min (u - 1 / 4) (3 / 4 - u)) ^ k)⁻¹) / 2)) := by
  have hd0 : 0 < min (u - 1 / 4) (3 / 4 - u) := lt_min (by linarith [hu.1]) (by linarith [hu.2])
  have hd1 : min (u - 1 / 4) (3 / 4 - u) ≤ 1 := (min_le_left _ _).trans (by linarith [hu.2])
  have h1 := re_exp_inv_pow_ge k hk (min (u - 1 / 4) (3 / 4 - u)) (u - 1 / 4) hd0 hd1
    (min_le_left _ _) (w - u) hw
  have h2 := re_exp_inv_pow_ge k hk (min (u - 1 / 4) (3 / 4 - u)) (3 / 4 - u) hd0 hd1
    (min_le_right _ _) (u - w) (by rw [norm_sub_rev]; exact hw)
  have e1 : (((u - 1 / 4 : ℝ) : ℂ) + (w - u)) = w - 1 / 4 := by push_cast; ring
  have e2 : (((3 / 4 - u : ℝ) : ℂ) + (u - w)) = 3 / 4 - w := by push_cast; ring
  rw [e1] at h1
  rw [e2] at h2
  unfold Gk
  rw [norm_mul, Complex.norm_exp, Complex.norm_exp, Complex.neg_re, Complex.neg_re,
    ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have p1 := Real.exp_pos (((u - 1 / 4) ^ k)⁻¹)
  have p2 := Real.exp_pos (((3 / 4 - u) ^ k)⁻¹)
  rcases min_choice (u - 1 / 4) (3 / 4 - u) with h | h
  · rw [h]; linarith
  · rw [h]; linarith

lemma Gk_iteratedDeriv_bound (k : ℕ) (hk : 1 ≤ k) {u : ℝ}
    (hu : u ∈ Set.Ioo (1 / 4 : ℝ) (3 / 4)) (n : ℕ) :
    ‖iteratedDeriv n (Gk k) (u : ℂ)‖ ≤
      n.factorial * Real.exp (-(Real.exp (((min (u - 1 / 4) (3 / 4 - u)) ^ k)⁻¹) / 2)) /
        ((min (u - 1 / 4) (3 / 4 - u)) ^ (k + 1) / (16 * k)) ^ n := by
  have hd0 : 0 < min (u - 1 / 4) (3 / 4 - u) := lt_min (by linarith [hu.1]) (by linarith [hu.2])
  have hd1 : min (u - 1 / 4) (3 / 4 - u) ≤ 1 := (min_le_left _ _).trans (by linarith [hu.2])
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hr0 : 0 < (min (u - 1 / 4) (3 / 4 - u)) ^ (k + 1) / (16 * k) := by positivity
  have hrd : (min (u - 1 / 4) (3 / 4 - u)) ^ (k + 1) / (16 * k) <
      min (u - 1 / 4) (3 / 4 - u) := by
    have : (min (u - 1 / 4) (3 / 4 - u)) ^ (k + 1) ≤ min (u - 1 / 4) (3 / 4 - u) := by
      calc (min (u - 1 / 4) (3 / 4 - u)) ^ (k + 1) ≤ (min (u - 1 / 4) (3 / 4 - u)) ^ 1 :=
            pow_le_pow_of_le_one hd0.le hd1 (by omega)
        _ = min (u - 1 / 4) (3 / 4 - u) := pow_one _
    rw [div_lt_iff₀ (by positivity)]
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have : min (u - 1 / 4) (3 / 4 - u) * 16 ≤ min (u - 1 / 4) (3 / 4 - u) * (16 * k) := by
      apply mul_le_mul_of_nonneg_left _ hd0.le; linarith
    linarith
  apply Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n hr0
  · apply DifferentiableOn.diffContOnCl
    rw [closure_ball _ hr0.ne']
    intro w hw
    rw [Metric.mem_closedBall, dist_eq_norm] at hw
    apply DifferentiableAt.differentiableWithinAt
    apply Gk_differentiableAt
    · intro h
      rw [h] at hw
      have : ‖(1 / 4 : ℂ) - (u : ℂ)‖ = u - 1 / 4 := by
        rw [show (1 / 4 : ℂ) - (u : ℂ) = ((1 / 4 - u : ℝ) : ℂ) by push_cast; ring,
          Complex.norm_real, Real.norm_eq_abs, abs_of_neg (by linarith [hu.1])]
        ring
      rw [this] at hw
      have := min_le_left (u - 1 / 4) (3 / 4 - u)
      linarith
    · intro h
      rw [h] at hw
      have : ‖(3 / 4 : ℂ) - (u : ℂ)‖ = 3 / 4 - u := by
        rw [show (3 / 4 : ℂ) - (u : ℂ) = ((3 / 4 - u : ℝ) : ℂ) by push_cast; ring,
          Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith [hu.2])]
      rw [this] at hw
      have := min_le_right (u - 1 / 4) (3 / 4 - u)
      linarith
  · intro w hw
    rw [mem_sphere_iff_norm] at hw
    exact Gk_sphere_bound k hk hu w hw.le

lemma key_ineq (q : ℝ) (hq : 1 ≤ q) (v : ℝ) (hv : 1 ≤ v) (n : ℕ) :
    v ^ (q * n) * Real.exp (-(Real.exp v / 2)) ≤
      (16 * q * Real.log (n + Real.exp 1)) ^ (q * n) := by
  have hn0 : (0 : ℝ) ≤ n := n.cast_nonneg
  have hL1 : 1 ≤ Real.log (n + Real.exp 1) := by
    rw [Real.le_log_iff_exp_le (by positivity)]
    linarith
  have hqn : 0 ≤ q * n := by positivity
  by_cases hvW : v ≤ 16 * q * Real.log (n + Real.exp 1)
  · calc v ^ (q * n) * Real.exp (-(Real.exp v / 2)) ≤ v ^ (q * n) * 1 := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          rw [Real.exp_le_one_iff]; have := Real.exp_pos v; linarith
      _ ≤ (16 * q * Real.log (n + Real.exp 1)) ^ (q * n) := by
          rw [mul_one]; exact Real.rpow_le_rpow (by linarith) hvW hqn
  · rw [not_le] at hvW
    have hv16 : 16 * q ≤ v := by nlinarith
    have h1 : v ^ (q * n) ≤ Real.exp (Real.exp v / 2) := by
      rw [Real.rpow_def_of_pos (by linarith)]
      apply Real.exp_le_exp.mpr
      have hn : (n : ℝ) < Real.exp (v / (16 * q)) := by
        have h2 : Real.log (n + Real.exp 1) < v / (16 * q) := by
          rw [lt_div_iff₀ (by positivity)]; linarith
        have h3 : (n : ℝ) + Real.exp 1 < Real.exp (v / (16 * q)) := by
          rw [← Real.log_lt_iff_lt_exp (by positivity)]; exact h2
        linarith [Real.exp_pos 1]
      have hlogv : Real.log v ≤ v :=
        (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
      have hlog0 : 0 ≤ Real.log v := Real.log_nonneg hv
      have he1 : Real.exp (v / (16 * q)) ≤ Real.exp (v / 2) := by
        apply Real.exp_le_exp.mpr
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith
      have he2 : v ^ 2 / 8 ≤ Real.exp (v / 2) := by
        have := Real.quadratic_le_exp_of_nonneg (x := v / 2) (by linarith)
        nlinarith
      have he3 : Real.exp v = Real.exp (v / 2) * Real.exp (v / 2) := by
        rw [← Real.exp_add]; ring_nf
      have h2vq : 2 * v * q ≤ Real.exp (v / 2) := by nlinarith
      have hE := Real.exp_pos (v / 2)
      calc Real.log v * (q * n) ≤ v * (q * Real.exp (v / 2)) := by
            apply mul_le_mul hlogv _ (by positivity) (by linarith)
            apply mul_le_mul_of_nonneg_left (hn.le.trans he1) (by linarith)
        _ = (v * q) * Real.exp (v / 2) := by ring
        _ ≤ (Real.exp (v / 2) / 2) * Real.exp (v / 2) := by
            apply mul_le_mul_of_nonneg_right _ hE.le; linarith
        _ = Real.exp v / 2 := by rw [he3]; ring
    calc v ^ (q * n) * Real.exp (-(Real.exp v / 2))
        ≤ Real.exp (Real.exp v / 2) * Real.exp (-(Real.exp v / 2)) := by
          apply mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
      _ = 1 := by rw [← Real.exp_add]; simp
      _ ≤ (16 * q * Real.log (n + Real.exp 1)) ^ (q * n) := Real.one_le_rpow (by nlinarith) hqn

lemma inv_pow_le_rpow (d : ℝ) (hd : 0 < d) (hd1 : d ≤ 1) (k : ℕ) (q : ℝ)
    (hqk : (k : ℝ) + 1 ≤ k * q) :
    (d ^ (k + 1))⁻¹ ≤ ((d ^ k)⁻¹) ^ q := by
  have ht : 1 ≤ d⁻¹ := (one_le_inv₀ hd).mpr hd1
  rw [← inv_pow, ← inv_pow]
  rw [← Real.rpow_natCast (d⁻¹) (k + 1), ← Real.rpow_natCast (d⁻¹) k,
    ← Real.rpow_mul (by positivity)]
  apply Real.rpow_le_rpow_of_exponent_le ht
  push_cast; linarith

lemma gk_iteratedDeriv_bound_Ioo (q : ℝ) (k : ℕ) (hk : 1 ≤ k) (hqk : (k : ℝ) + 1 ≤ k * q)
    (hq : 1 ≤ q) {u : ℝ} (hu : u ∈ Set.Ioo (1 / 4 : ℝ) (3 / 4)) (n : ℕ) :
    |iteratedDeriv n (gk k) u| ≤ (16 * k * (16 * q) ^ q) ^ n * Mw q n := by
  have hre := iteratedDeriv_eq_re (Gk k) (gk k) (Set.Ioo (1 / 4) (3 / 4)) isOpen_Ioo
    (fun x hx => Gk_analyticAt k
      (fun h => by have := congrArg Complex.re h; norm_num at this; linarith [hx.1])
      (fun h => by have := congrArg Complex.re h; norm_num at this; linarith [hx.2]))
    (fun x hx => gk_eq_re k hx) n u hu
  rw [hre]
  refine (Complex.abs_re_le_norm _).trans ?_
  refine (Gk_iteratedDeriv_bound k hk hu n).trans ?_
  have hd0 : 0 < min (u - 1 / 4) (3 / 4 - u) := lt_min (by linarith [hu.1]) (by linarith [hu.2])
  have hd1 : min (u - 1 / 4) (3 / 4 - u) ≤ 1 := (min_le_left _ _).trans (by linarith [hu.2])
  generalize min (u - 1 / 4) (3 / 4 - u) = d at hd0 hd1 ⊢
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hv1 : 1 ≤ (d ^ k)⁻¹ := (one_le_inv₀ (pow_pos hd0 k)).mpr (pow_le_one₀ hd0.le hd1)
  have hkey := key_ineq q hq ((d ^ k)⁻¹) hv1 n
  have hdi := inv_pow_le_rpow d hd0 hd1 k q hqk
  have hE0 : 0 ≤ Real.exp (-(Real.exp ((d ^ k)⁻¹) / 2)) := (Real.exp_pos _).le
  calc (n.factorial : ℝ) * Real.exp (-(Real.exp ((d ^ k)⁻¹) / 2)) / (d ^ (k + 1) / (16 * k)) ^ n
      = (n.factorial : ℝ) * (16 * k) ^ n *
          (((d ^ (k + 1))⁻¹) ^ n * Real.exp (-(Real.exp ((d ^ k)⁻¹) / 2))) := by
        rw [div_pow, inv_pow]
        field_simp
    _ ≤ (n.factorial : ℝ) * (16 * k) ^ n *
          ((((d ^ k)⁻¹) ^ q) ^ n * Real.exp (-(Real.exp ((d ^ k)⁻¹) / 2))) := by
        gcongr
    _ = (n.factorial : ℝ) * (16 * k) ^ n *
          (((d ^ k)⁻¹) ^ (q * n) * Real.exp (-(Real.exp ((d ^ k)⁻¹) / 2))) := by
        rw [← Real.rpow_natCast (((d ^ k)⁻¹) ^ q) n, ← Real.rpow_mul (by positivity)]
    _ ≤ (n.factorial : ℝ) * (16 * k) ^ n * ((16 * q * Real.log (n + Real.exp 1)) ^ (q * n)) := by
        gcongr
    _ = (16 * k * (16 * q) ^ q) ^ n * Mw q n := by
        have hL0 : 0 ≤ Real.log (n + Real.exp 1) := by
          apply Real.log_nonneg
          have := Real.add_one_le_exp 1
          have : (0 : ℝ) ≤ n := n.cast_nonneg
          linarith
        unfold Mw
        rw [Real.mul_rpow (by positivity) hL0, Real.rpow_mul (by positivity),
          Real.rpow_natCast]
        ring

end L2aux

namespace L2aux

lemma nat_le_infty (n : ℕ) : ((n : ℕ∞) : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) := by
  exact_mod_cast le_top

lemma gk_iteratedDeriv_bound (q : ℝ) (k : ℕ) (hk : 1 ≤ k) (hodd : Odd k)
    (hqk : (k : ℝ) + 1 ≤ k * q) (hq : 1 ≤ q) (n : ℕ) (u : ℝ) :
    |iteratedDeriv n (gk k) u| ≤ (16 * k * (16 * q) ^ q) ^ n * Mw q n := by
  have hB0 : 0 ≤ (16 * (k : ℝ) * (16 * q) ^ q) ^ n * Mw q n := by
    unfold Mw
    have hL0 : 0 ≤ Real.log (n + Real.exp 1) := by
      apply Real.log_nonneg
      have := Real.add_one_le_exp 1
      have : (0 : ℝ) ≤ n := n.cast_nonneg
      linarith
    positivity
  have hcont : Continuous (iteratedDeriv n (gk k)) :=
    (gk_contDiff k).continuous_iteratedDeriv n (nat_le_infty n)
  by_cases hI : u ∈ Set.Icc (1 / 4 : ℝ) (3 / 4)
  · have hcl : IsClosed {x | |iteratedDeriv n (gk k) x| ≤ (16 * k * (16 * q) ^ q) ^ n * Mw q n} :=
      isClosed_le (continuous_abs.comp hcont) continuous_const
    have hsub : Set.Ioo (1 / 4 : ℝ) (3 / 4) ⊆
        {x | |iteratedDeriv n (gk k) x| ≤ (16 * k * (16 * q) ^ q) ^ n * Mw q n} :=
      fun x hx => gk_iteratedDeriv_bound_Ioo q k hk hqk hq hx n
    have h := hcl.closure_subset_iff.mpr hsub
    rw [closure_Ioo (by norm_num)] at h
    exact h hI
  · rw [Set.mem_Icc, not_and_or, not_le, not_le] at hI
    rcases hI with h1 | h1
    · have hev : gk k =ᶠ[nhds u] fun _ => (0 : ℝ) := by
        filter_upwards [Iio_mem_nhds h1] with y hy
        exact gk_zero_left hodd (le_of_lt hy)
      rw [hev.iteratedDeriv_eq, iteratedDeriv_const]
      split_ifs <;> simpa using hB0
    · have hev : gk k =ᶠ[nhds u] fun _ => (0 : ℝ) := by
        filter_upwards [Ioi_mem_nhds h1] with y hy
        exact gk_zero_right hodd (le_of_lt hy)
      rw [hev.iteratedDeriv_eq, iteratedDeriv_const]
      split_ifs <;> simpa using hB0

noncomputable def Ik (k : ℕ) : ℝ := ∫ t in (0 : ℝ)..1, gk k t

noncomputable def Fk (k : ℕ) (u : ℝ) : ℝ := (∫ t in (0 : ℝ)..u, gk k t) / Ik k

lemma gk_continuous (k : ℕ) : Continuous (gk k) := (gk_contDiff k).continuous

lemma integral_gk_eq_zero_left {k : ℕ} (hodd : Odd k) {a b : ℝ} (hab : a ≤ b) (hb : b ≤ 1 / 4) :
    ∫ t in a..b, gk k t = 0 := by
  rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) ?_]
  · simp
  · intro t ht
    rw [Set.uIcc_of_le hab] at ht
    exact gk_zero_left hodd (ht.2.trans hb)

lemma integral_gk_eq_zero_right {k : ℕ} (hodd : Odd k) {a b : ℝ} (hab : a ≤ b) (ha : 3 / 4 ≤ a) :
    ∫ t in a..b, gk k t = 0 := by
  rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) ?_]
  · simp
  · intro t ht
    rw [Set.uIcc_of_le hab] at ht
    exact gk_zero_right hodd (ha.trans ht.1)

lemma Ik_pos {k : ℕ} (hodd : Odd k) : 0 < Ik k := by
  have hc := gk_continuous k
  have hi : ∀ a b : ℝ, IntervalIntegrable (gk k) MeasureTheory.volume a b :=
    fun a b => hc.intervalIntegrable a b
  unfold Ik
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 (1 / 4)) (hi (1 / 4) 1),
    ← intervalIntegral.integral_add_adjacent_intervals (hi (1 / 4) (3 / 4)) (hi (3 / 4) 1)]
  have h0 := integral_gk_eq_zero_left hodd (a := 0) (b := 1 / 4) (by norm_num) le_rfl
  have h1 := integral_gk_eq_zero_right hodd (a := 3 / 4) (b := 1) (by norm_num) le_rfl
  have h2 : 0 < ∫ t in (1 / 4 : ℝ)..(3 / 4), gk k t :=
    intervalIntegral.intervalIntegral_pos_of_pos_on (hi _ _) (fun x hx => gk_pos k hx)
      (by norm_num)
  linarith

lemma Fk_hasDerivAt (k : ℕ) (u : ℝ) : HasDerivAt (Fk k) (gk k u / Ik k) u :=
  (((gk_continuous k).integral_hasStrictDerivAt 0 u).hasDerivAt).div_const _

lemma Fk_deriv (k : ℕ) : deriv (Fk k) = fun u => gk k u / Ik k :=
  funext fun u => (Fk_hasDerivAt k u).deriv

lemma Fk_contDiff (k : ℕ) : ContDiff ℝ ∞ (Fk k) := by
  rw [contDiff_infty_iff_deriv]
  refine ⟨fun u => (Fk_hasDerivAt k u).differentiableAt, ?_⟩
  rw [Fk_deriv]
  exact (gk_contDiff k).div_const _

lemma Fk_iteratedDeriv_succ (k : ℕ) (n : ℕ) (u : ℝ) :
    iteratedDeriv (n + 1) (Fk k) u = iteratedDeriv n (gk k) u / Ik k := by
  rw [iteratedDeriv_succ', Fk_deriv]
  exact iteratedDeriv_div_const _ _

lemma Mw_mono (q : ℝ) (hq : 0 ≤ q) (m : ℕ) : Mw q m ≤ Mw q (m + 1) := by
  unfold Mw
  have hm0 : (0 : ℝ) ≤ m := m.cast_nonneg
  have he := Real.add_one_le_exp 1
  have hL1 : 1 ≤ Real.log ((m : ℝ) + Real.exp 1) := by
    rw [Real.le_log_iff_exp_le (by positivity)]; linarith
  have hL2 : Real.log ((m : ℝ) + Real.exp 1) ≤ Real.log (((m + 1 : ℕ) : ℝ) + Real.exp 1) := by
    apply Real.log_le_log (by positivity); push_cast; linarith
  apply mul_le_mul
  · exact_mod_cast Nat.factorial_le (Nat.le_succ m)
  · calc Real.log ((m : ℝ) + Real.exp 1) ^ (q * m)
        ≤ Real.log ((m : ℝ) + Real.exp 1) ^ (q * ((m + 1 : ℕ) : ℝ)) := by
          apply Real.rpow_le_rpow_of_exponent_le hL1; push_cast; nlinarith
      _ ≤ Real.log (((m + 1 : ℕ) : ℝ) + Real.exp 1) ^ (q * ((m + 1 : ℕ) : ℝ)) := by
          apply Real.rpow_le_rpow (by linarith) hL2 (by positivity)
  · apply Real.rpow_nonneg; linarith
  · positivity

end L2aux

open L2aux in
theorem solution (q : ℝ) (hq : 1 < q) :
    ∃ F : ℝ → ℝ, ContDiffOn ℝ ∞ F (Set.Icc 0 1) ∧ MonotoneOn F (Set.Icc 0 1) ∧
      (∀ u ∈ Set.Icc (0 : ℝ) (1 / 4), F u = 0) ∧
      (∀ u ∈ Set.Icc (3 / 4 : ℝ) 1, F u = 1) ∧
      (∀ u ∈ Set.Icc (0 : ℝ) 1, 0 ≤ derivWithin F (Set.Icc 0 1) u) ∧
      (∃ CF RF : ℝ, 0 < CF ∧ 0 < RF ∧ ∀ n : ℕ, 1 ≤ n → ∀ u ∈ Set.Icc (0 : ℝ) 1,
        |iteratedDerivWithin n F (Set.Icc 0 1) u| ≤ CF * RF ^ n * Mw q n) ∧
      (∃ Cf Rf : ℝ, 0 < Cf ∧ 0 < Rf ∧ ∀ n : ℕ, ∀ u ∈ Set.Icc (0 : ℝ) 1,
        |iteratedDerivWithin n (derivWithin F (Set.Icc 0 1)) (Set.Icc 0 1) u| ≤
          Cf * Rf ^ n * Mw q n) := by
  obtain ⟨k, hk1, hodd, hqk⟩ : ∃ k : ℕ, 1 ≤ k ∧ Odd k ∧ (k : ℝ) + 1 ≤ k * q := by
    obtain ⟨m, hm⟩ := exists_nat_gt (1 / (q - 1))
    refine ⟨2 * m + 1, by omega, ⟨m, rfl⟩, ?_⟩
    have hq1 : 0 < q - 1 := by linarith
    have h1 : 1 < m * (q - 1) := by rwa [div_lt_iff₀ hq1] at hm
    push_cast
    nlinarith
  have hq1 : 1 ≤ q := hq.le
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk1
  have hR : 0 < 16 * (k : ℝ) * (16 * q) ^ q := by positivity
  have hI := Ik_pos hodd
  have hFc := Fk_contDiff k
  have hEqOn : Set.EqOn (derivWithin (Fk k) (Set.Icc 0 1)) (fun v => gk k v / Ik k)
      (Set.Icc 0 1) := by
    intro v hv
    rw [(Fk_hasDerivAt k v).differentiableAt.derivWithin (uniqueDiffOn_Icc_zero_one v hv)]
    exact (Fk_hasDerivAt k v).deriv
  refine ⟨Fk k, hFc.contDiffOn, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- monotone
    apply Monotone.monotoneOn
    apply monotone_of_deriv_nonneg (fun u => (Fk_hasDerivAt k u).differentiableAt)
    intro u
    rw [Fk_deriv]
    exact div_nonneg (gk_nonneg k u) hI.le
  · intro u hu
    unfold Fk
    rw [integral_gk_eq_zero_left hodd hu.1 hu.2, zero_div]
  · intro u hu
    have hi : ∀ a b : ℝ, IntervalIntegrable (gk k) MeasureTheory.volume a b :=
      fun a b => (gk_continuous k).intervalIntegrable a b
    have h1 : ∫ t in (0 : ℝ)..u, gk k t = Ik k := by
      unfold Ik
      rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 u) (hi u 1),
        integral_gk_eq_zero_right hodd hu.2 hu.1, add_zero]
    unfold Fk
    rw [h1, div_self hI.ne']
  · intro u hu
    rw [hEqOn hu]
    exact div_nonneg (gk_nonneg k u) hI.le
  · refine ⟨1 / (Ik k * (16 * k * (16 * q) ^ q)), 16 * k * (16 * q) ^ q, by positivity, hR, ?_⟩
    intro n hn u hu
    rw [iteratedDerivWithin_eq_iteratedDeriv uniqueDiffOn_Icc_zero_one
      (hFc.contDiffAt.of_le (nat_le_infty n)) hu]
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [Fk_iteratedDeriv_succ, abs_div, abs_of_pos hI]
    have hb := gk_iteratedDeriv_bound q k hk1 hodd hqk hq1 m u
    have hM := Mw_mono q (by linarith) m
    have hpow : (16 * (k : ℝ) * (16 * q) ^ q) ^ m ≥ 0 := by positivity
    rw [div_le_iff₀ hI]
    calc |iteratedDeriv m (gk k) u| ≤ (16 * k * (16 * q) ^ q) ^ m * Mw q m := hb
      _ ≤ (16 * k * (16 * q) ^ q) ^ m * Mw q (m + 1) := mul_le_mul_of_nonneg_left hM hpow
      _ = 1 / (Ik k * (16 * k * (16 * q) ^ q)) * (16 * k * (16 * q) ^ q) ^ (m + 1) *
            Mw q (m + 1) * Ik k := by
          field_simp
          ring
  · refine ⟨1 / Ik k, 16 * k * (16 * q) ^ q, by positivity, hR, ?_⟩
    intro n u hu
    rw [iteratedDerivWithin_congr hEqOn hu]
    rw [iteratedDerivWithin_eq_iteratedDeriv uniqueDiffOn_Icc_zero_one
      (((gk_contDiff k).div_const (Ik k)).contDiffAt.of_le (nat_le_infty n)) hu]
    rw [iteratedDeriv_div_const, abs_div, abs_of_pos hI]
    have hb := gk_iteratedDeriv_bound q k hk1 hodd hqk hq1 n u
    rw [div_le_iff₀ hI]
    calc |iteratedDeriv n (gk k) u| ≤ (16 * k * (16 * q) ^ q) ^ n * Mw q n := hb
      _ = 1 / Ik k * (16 * k * (16 * q) ^ q) ^ n * Mw q n * Ik k := by
          field_simp
