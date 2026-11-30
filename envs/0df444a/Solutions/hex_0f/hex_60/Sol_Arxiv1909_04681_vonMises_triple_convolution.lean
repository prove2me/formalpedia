-- Prove2me | solution 1 for Arxiv1909_04681.vonMises_triple_convolution
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-11-29T11:12:34.780078+00:00
-- url     : https://prove2.me/submissions/f9b1e274-d023-4acf-bfdb-0387e51286f0

import Mathlib
import Definitions.hex_42.hex_f8.Def_Arxiv1909_04681_Basic

open Filter Topology Asymptotics

namespace VMTripleConv

open Real Complex MeasureTheory Arxiv1909_04681

lemma term_summable (n : ℕ) (z : ℝ) :
    Summable (fun k : ℕ => (z ^ 2 / 4) ^ k /
      ((Nat.factorial k : ℝ) * (Nat.factorial (n + k) : ℝ))) := by
  refine Summable.of_norm_bounded (Real.summable_pow_div_factorial (z ^ 2 / 4)) (fun k => ?_)
  have h1 : (1 : ℝ) ≤ (Nat.factorial (n + k) : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero _)
  have h2 : (0 : ℝ) < (Nat.factorial k : ℝ) := by exact_mod_cast Nat.factorial_pos k
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  apply div_le_div_of_nonneg_left (by positivity) h2
  nlinarith

lemma besselI_nonneg (n : ℕ) {z : ℝ} (hz : 0 ≤ z) : 0 ≤ besselI n z := by
  unfold besselI
  exact mul_nonneg (by positivity) (tsum_nonneg fun k => by positivity)

lemma besselI_zero_ge_one (z : ℝ) : 1 ≤ besselI 0 z := by
  unfold besselI
  simp only [pow_zero, one_mul, zero_add]
  have := (term_summable 0 z).le_tsum 0 (fun k _ => by positivity)
  simpa using this

lemma besselI_le (n : ℕ) {z : ℝ} (hz : 0 ≤ z) :
    besselI n z ≤ (z / 2) ^ n / (Nat.factorial n : ℝ) * Real.exp (z ^ 2 / 4) := by
  unfold besselI
  have hn : (0 : ℝ) < (Nat.factorial n : ℝ) := by exact_mod_cast Nat.factorial_pos n
  have hexp : Real.exp (z ^ 2 / 4) = ∑' k : ℕ, (z ^ 2 / 4) ^ k / (Nat.factorial k : ℝ) := by
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  have hle : ∑' k : ℕ, (z ^ 2 / 4) ^ k / ((Nat.factorial k : ℝ) * (Nat.factorial (n + k) : ℝ)) ≤
      (∑' k : ℕ, (z ^ 2 / 4) ^ k / (Nat.factorial k : ℝ)) / (Nat.factorial n : ℝ) := by
    rw [← tsum_div_const]
    refine (term_summable n z).tsum_le_tsum (fun k => ?_)
      ((Real.summable_pow_div_factorial _).div_const _)
    have h2 : (0 : ℝ) < (Nat.factorial k : ℝ) := by exact_mod_cast Nat.factorial_pos k
    have h3 : (Nat.factorial n : ℝ) ≤ (Nat.factorial (n + k) : ℝ) := by
      exact_mod_cast Nat.factorial_le (Nat.le_add_right n k)
    rw [div_div]
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    exact mul_le_mul_of_nonneg_left h3 h2.le
  rw [hexp, div_mul_eq_mul_div, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left hle (by positivity)

lemma integral_exp_int (k : ℤ) :
    ∫ y in (0 : ℝ)..2 * π, Complex.exp ((k : ℂ) * I * y) = if k = 0 then (2 * π : ℂ) else 0 := by
  split_ifs with hk
  · subst hk; simp
  · have hc : (k : ℂ) * I ≠ 0 := mul_ne_zero (by exact_mod_cast hk) I_ne_zero
    rw [integral_exp_mul_complex hc]
    have : Complex.exp ((k : ℂ) * I * (2 * (π : ℂ))) = 1 := by
      rw [show (k : ℂ) * I * (2 * (π : ℂ)) = k * (2 * π * I) by ring]
      exact Complex.exp_int_mul_two_pi_mul_I k
    push_cast
    simp [this]

lemma exp_mul_hasSum (u v : ℂ) :
    HasSum (fun p : ℕ × ℕ => u ^ p.1 / (Nat.factorial p.1 : ℂ) * (v ^ p.2 / (Nat.factorial p.2 : ℂ)))
      (Complex.exp u * Complex.exp v) := by
  have hu : HasSum (fun n : ℕ => u ^ n / (Nat.factorial n : ℂ)) (Complex.exp u) := by
    rw [Complex.exp_eq_exp_ℂ]; exact NormedSpace.expSeries_div_hasSum_exp u
  have hv : HasSum (fun n : ℕ => v ^ n / (Nat.factorial n : ℂ)) (Complex.exp v) := by
    rw [Complex.exp_eq_exp_ℂ]; exact NormedSpace.expSeries_div_hasSum_exp v
  have hsu : Summable (fun n : ℕ => ‖u ^ n / (Nat.factorial n : ℂ)‖) := by
    simpa [norm_div, norm_pow] using Real.summable_pow_div_factorial ‖u‖
  have hsv : Summable (fun n : ℕ => ‖v ^ n / (Nat.factorial n : ℂ)‖) := by
    simpa [norm_div, norm_pow] using Real.summable_pow_div_factorial ‖v‖
  set f : ℕ → ℂ := fun n => u ^ n / (Nat.factorial n : ℂ) with hf
  set g : ℕ → ℂ := fun n => v ^ n / (Nat.factorial n : ℂ) with hg
  have := HasSum.mul (f := f) (g := g) hu hv (summable_mul_of_summable_norm hsu hsv)
  exact this

lemma exp_cos_eq (κ y : ℝ) : ((Real.exp (κ * Real.cos y) : ℝ) : ℂ) =
    Complex.exp ((κ / 2 : ℂ) * Complex.exp (y * I)) * Complex.exp ((κ / 2 : ℂ) * Complex.exp (-(y * I))) := by
  rw [← Complex.exp_add, Complex.ofReal_exp]
  congr 1
  push_cast
  rw [Complex.cos, neg_mul]
  ring

lemma term_eq (κ y : ℝ) (n : ℤ) (p : ℕ × ℕ) :
    Complex.exp (-(n * y) * I) * (((κ / 2 : ℂ) * Complex.exp (y * I)) ^ p.1 / (Nat.factorial p.1 : ℂ) *
      (((κ / 2 : ℂ) * Complex.exp (-(y * I))) ^ p.2 / (Nat.factorial p.2 : ℂ))) =
    (((κ / 2) ^ (p.1 + p.2) / ((Nat.factorial p.1 : ℝ) * (Nat.factorial p.2 : ℝ)) : ℝ) : ℂ) *
      Complex.exp ((((p.1 : ℤ) - p.2 - n : ℤ) : ℂ) * I * y) := by
  have h : ((((p.1 : ℤ) - p.2 - n : ℤ) : ℂ) * I * y) =
      (p.1 : ℂ) * (y * I) + (p.2 : ℂ) * (-(y * I)) + (-(n * y) * I) := by push_cast; ring
  rw [h, Complex.exp_add, Complex.exp_add, Complex.exp_nat_mul, Complex.exp_nat_mul]
  have h1 : (Nat.factorial p.1 : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  have h2 : (Nat.factorial p.2 : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  push_cast
  field_simp
  ring

lemma bessel_integral (κ : ℝ) (n : ℤ) :
    ∫ y in (0 : ℝ)..2 * π, Complex.exp (-(n * y) * I) * ((Real.exp (κ * Real.cos y) : ℝ) : ℂ) =
      ((2 * π * besselI n.natAbs κ : ℝ) : ℂ) := by
  set c : ℕ × ℕ → ℝ := fun p => (κ / 2) ^ (p.1 + p.2) / ((Nat.factorial p.1 : ℝ) * (Nat.factorial p.2 : ℝ))
    with hc
  set F : ℕ × ℕ → ℝ → ℂ := fun p y =>
    (c p : ℂ) * Complex.exp ((((p.1 : ℤ) - p.2 - n : ℤ) : ℂ) * I * y) with hF
  set b : ℕ × ℕ → ℝ → ℝ := fun p _ =>
    (|κ| / 2) ^ p.1 / (Nat.factorial p.1 : ℝ) * ((|κ| / 2) ^ p.2 / (Nat.factorial p.2 : ℝ)) with hb
  have hbs : Summable (fun p : ℕ × ℕ =>
      (|κ| / 2) ^ p.1 / (Nat.factorial p.1 : ℝ) * ((|κ| / 2) ^ p.2 / (Nat.factorial p.2 : ℝ))) := by
    set f : ℕ → ℝ := fun n => (|κ| / 2) ^ n / (Nat.factorial n : ℝ) with hf
    have := Summable.mul_of_nonneg (f := f) (g := f) (Real.summable_pow_div_factorial _)
      (Real.summable_pow_div_factorial _) (fun n => by simp only [hf]; positivity)
      (fun n => by simp only [hf]; positivity)
    exact this
  have hlim : ∀ y : ℝ, HasSum (fun p => F p y)
      (Complex.exp (-(n * y) * I) * ((Real.exp (κ * Real.cos y) : ℝ) : ℂ)) := by
    intro y
    have e : (fun p => F p y) = fun p : ℕ × ℕ => Complex.exp (-(n * y) * I) *
        (((κ / 2 : ℂ) * Complex.exp (y * I)) ^ p.1 / (Nat.factorial p.1 : ℂ) *
        (((κ / 2 : ℂ) * Complex.exp (-(y * I))) ^ p.2 / (Nat.factorial p.2 : ℂ))) := by
      funext p; rw [term_eq]
    rw [e, exp_cos_eq]
    exact (exp_mul_hasSum _ _).mul_left _
  have hint := intervalIntegral.hasSum_integral_of_dominated_convergence (μ := volume)
    (a := 0) (b := 2 * π) (F := F) b
    (fun p => (by simp only [hF]; fun_prop : Continuous (F p)).aestronglyMeasurable)
    (fun p => by
      refine Filter.Eventually.of_forall fun t _ => ?_
      simp only [hF, hb, hc]
      rw [norm_mul, show ((((p.1 : ℤ) - p.2 - n : ℤ) : ℂ) * I * t) =
        (((((p.1 : ℤ) - p.2 - n : ℤ) : ℝ) * t : ℝ) : ℂ) * I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_div,
        abs_pow, abs_div, abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ (Nat.factorial p.1 : ℝ)),
        abs_of_nonneg (by positivity : (0:ℝ) ≤ (Nat.factorial p.2 : ℝ))]
      rw [abs_two, pow_add]
      field_simp
      rfl)
    (Filter.Eventually.of_forall fun t _ => hbs)
    (by simp only [hb]; exact intervalIntegrable_const)
    (Filter.Eventually.of_forall fun t _ => hlim t)
  have hIF : ∀ p : ℕ × ℕ, ∫ t in (0 : ℝ)..2 * π, F p t =
      (c p : ℂ) * (if (p.1 : ℤ) - p.2 - n = 0 then (2 * π : ℂ) else 0) := by
    intro p
    simp only [hF]
    rw [intervalIntegral.integral_const_mul, integral_exp_int]
  simp only [hIF] at hint
  set m := n.natAbs with hm
  set e : ℕ → ℕ × ℕ := fun k => (k + n.toNat, k + (-n).toNat) with he
  have he_inj : Function.Injective e := by
    intro k k' h
    simp only [he, Prod.mk.injEq] at h
    omega
  have hsupp : ∀ p ∉ Set.range e,
      (c p : ℂ) * (if (p.1 : ℤ) - p.2 - n = 0 then (2 * π : ℂ) else 0) = 0 := by
    intro p hp
    rw [if_neg, mul_zero]
    intro h
    apply hp
    refine ⟨min p.1 p.2, ?_⟩
    simp only [he, Prod.ext_iff]
    omega
  have h1 := (he_inj.hasSum_iff hsupp).mpr hint
  have h2 : HasSum (fun k : ℕ => ((2 * π * ((κ / 2) ^ m * ((κ ^ 2 / 4) ^ k /
      ((Nat.factorial k : ℝ) * (Nat.factorial (m + k) : ℝ)))) : ℝ) : ℂ))
      ((2 * π * besselI m κ : ℝ) : ℂ) := by
    rw [Complex.hasSum_ofReal]
    unfold besselI
    exact (((term_summable m κ).hasSum).mul_left ((κ / 2) ^ m)).mul_left (2 * π)
  refine h1.unique (h2.congr_fun ?_)
  intro k
  simp only [Function.comp, he, hc]
  rw [if_pos (by push_cast; omega)]
  obtain ⟨j, rfl | rfl⟩ := Int.eq_nat_or_neg n
  · have : m = j := by simp [hm]
    rw [this, show κ ^ 2 / 4 = (κ / 2) ^ 2 by ring, ← pow_mul]
    simp only [Int.toNat_natCast, Int.toNat_neg_natCast, add_zero]
    have h1 : (Nat.factorial k : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
    have h2 : (Nat.factorial (k + j) : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
    push_cast
    rw [add_comm j k]
    field_simp
    ring
  · have : m = j := by simp [hm]
    rw [this, show κ ^ 2 / 4 = (κ / 2) ^ 2 by ring, ← pow_mul]
    simp only [neg_neg, Int.toNat_natCast, Int.toNat_neg_natCast, add_zero]
    have h1 : (Nat.factorial k : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
    have h2 : (Nat.factorial (k + j) : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
    push_cast
    rw [add_comm j k]
    field_simp
    ring

lemma exp_periodic (n : ℤ) (x : ℝ) :
    Complex.exp (-(n * ((x + 2 * π : ℝ) : ℂ)) * I) = Complex.exp (-(n * (x : ℂ)) * I) := by
  rw [show -((n : ℂ) * ((x + 2 * π : ℝ) : ℂ)) * I = -(n * x) * I + ((-n : ℤ) : ℂ) * (2 * π * I) by
    push_cast; ring, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

lemma shift_integral (g : ℝ → ℂ) (hg : Function.Periodic g (2 * π)) (φ : ℝ) (n : ℤ) :
    ∫ x in (0 : ℝ)..2 * π, Complex.exp (-(n * x) * I) * g (x - φ) =
      Complex.exp (-(n * φ) * I) * ∫ x in (0 : ℝ)..2 * π, Complex.exp (-(n * x) * I) * g x := by
  set h : ℝ → ℂ := fun y => Complex.exp (-(n * ((y + φ : ℝ) : ℂ)) * I) * g y with hh
  have hper : Function.Periodic h (2 * π) := by
    intro y
    simp only [hh]
    rw [show y + 2 * π + φ = (y + φ) + 2 * π by ring, exp_periodic n (y + φ), hg y]
  have e1 : (fun x : ℝ => Complex.exp (-(n * x) * I) * g (x - φ)) = fun x => h (x - φ) := by
    funext x; simp [hh]
  rw [e1, intervalIntegral.integral_comp_sub_right h φ]
  have := hper.intervalIntegral_add_eq (0 - φ) 0
  rw [show (2 * π - φ) = 0 - φ + 2 * π by ring, this, zero_add]
  simp only [hh]
  rw [← intervalIntegral.integral_const_mul]
  congr 1; funext y
  rw [show -((n : ℂ) * ((y + φ : ℝ) : ℂ)) * I = -(n * φ) * I + -(n * y) * I by push_cast; ring,
    Complex.exp_add]
  ring

/-- Convolution over one period. -/
noncomputable def conv (f g : ℝ → ℝ) (x : ℝ) : ℝ := ∫ φ in (0 : ℝ)..2 * π, f φ * g (x - φ)

/-- Unnormalised Fourier coefficient over `[0, 2π]`. -/
noncomputable def C (f : ℝ → ℝ) (n : ℤ) : ℂ := ∫ x in (0 : ℝ)..2 * π, Complex.exp (-(n * x) * I) * (f x : ℂ)

lemma conv_continuous {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) :
    Continuous (conv f g) :=
  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun x φ => f φ * g (x - φ)) (by fun_prop) _ _

lemma conv_periodic {f g : ℝ → ℝ} (hg : Function.Periodic g (2 * π)) :
    Function.Periodic (conv f g) (2 * π) := by
  intro x
  simp only [conv]
  congr 1; funext φ
  rw [show x + 2 * π - φ = (x - φ) + 2 * π by ring, hg]

lemma conv_C {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hgp : Function.Periodic g (2 * π)) (n : ℤ) : C (conv f g) n = C f n * C g n := by
  simp only [C, conv]
  have e1 : ∀ x : ℝ, Complex.exp (-(n * x) * I) * (((∫ φ in (0 : ℝ)..2 * π, f φ * g (x - φ)) : ℝ) : ℂ) =
      ∫ φ in (0 : ℝ)..2 * π, Complex.exp (-(n * x) * I) * ((f φ : ℂ) * (g (x - φ) : ℂ)) := by
    intro x
    rw [← intervalIntegral.integral_ofReal, ← intervalIntegral.integral_const_mul]
    push_cast; rfl
  rw [intervalIntegral.integral_congr (fun x _ => e1 x)]
  rw [intervalIntegral_intervalIntegral_swap]
  · have e2 : ∀ φ : ℝ, ∫ x in (0 : ℝ)..2 * π, Complex.exp (-(n * x) * I) * ((f φ : ℂ) * (g (x - φ) : ℂ)) =
        Complex.exp (-(n * φ) * I) * (f φ : ℂ) *
          ∫ x in (0 : ℝ)..2 * π, Complex.exp (-(n * x) * I) * (g x : ℂ) := by
      intro φ
      have := shift_integral (fun y => (g y : ℂ)) (fun y => by simp only [hgp y]) φ n
      rw [mul_comm (Complex.exp _) (f φ : ℂ), mul_assoc, ← this, ← intervalIntegral.integral_const_mul]
      congr 1; funext x; ring
    rw [intervalIntegral.integral_congr (fun φ _ => e2 φ), intervalIntegral.integral_mul_const]
  · refine (ContinuousOn.integrableOn_compact (isCompact_uIcc.prod isCompact_uIcc) ?_).mono_set
      (Set.prod_mono Set.uIoc_subset_uIcc Set.uIoc_subset_uIcc)
    exact Continuous.continuousOn (by fun_prop : Continuous (fun p : ℝ × ℝ =>
      Complex.exp (-(n * (p.1 : ℂ)) * I) * ((f p.2 : ℂ) * (g (p.1 - p.2) : ℂ))))

lemma vonMises_continuous (μ κ : ℝ) : Continuous (vonMises μ κ) := by
  unfold vonMises; fun_prop

lemma vonMises_periodic (μ κ : ℝ) : Function.Periodic (vonMises μ κ) (2 * π) := by
  intro x
  unfold vonMises
  rw [show x + 2 * π - μ = (x - μ) + 2 * π by ring, Real.cos_add_two_pi]

lemma vonMises_C (μ κ : ℝ) (n : ℤ) :
    C (vonMises μ κ) n = Complex.exp (-(n * μ) * I) * ((besselI n.natAbs κ / besselI 0 κ : ℝ) : ℂ) := by
  have hI0 : besselI 0 κ ≠ 0 := (lt_of_lt_of_le one_pos (besselI_zero_ge_one κ)).ne'
  set g : ℝ → ℂ := fun y => ((Real.exp (κ * Real.cos y) / (2 * π * besselI 0 κ) : ℝ) : ℂ) with hg
  have hgp : Function.Periodic g (2 * π) := by
    intro y; simp only [hg, Real.cos_add_two_pi]
  have := shift_integral g hgp μ n
  simp only [C]
  have e : (fun x : ℝ => Complex.exp (-(n * x) * I) * ((vonMises μ κ x : ℝ) : ℂ)) =
      fun x : ℝ => Complex.exp (-(n * x) * I) * g (x - μ) := by
    funext x; simp [hg, vonMises]
  rw [e, this]
  congr 1
  have e2 : (fun x : ℝ => Complex.exp (-(n * x) * I) * g x) = fun x : ℝ =>
      ((1 / (2 * π * besselI 0 κ) : ℝ) : ℂ) *
        (Complex.exp (-(n * x) * I) * ((Real.exp (κ * Real.cos x) : ℝ) : ℂ)) := by
    funext x; simp only [hg]; push_cast; ring
  rw [e2, intervalIntegral.integral_const_mul, bessel_integral]
  push_cast
  field_simp

lemma coeffOn_eq (f : ℝ → ℝ) (b : ℝ) (hb : b = 2 * π) (hab : 0 < b) (n : ℤ) :
    fourierCoeffOn hab (fun x => (f x : ℂ)) n = (1 / (2 * π) : ℂ) * C f n := by
  subst hb
  rw [fourierCoeffOn_eq_integral, Complex.real_smul, C]
  push_cast
  rw [sub_zero]
  congr 1
  refine intervalIntegral.integral_congr (fun x _ => ?_)
  simp only [smul_eq_mul]
  rw [fourier_coe_apply]
  congr 2
  have : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  push_cast
  simp only [sub_zero]
  field_simp

lemma G_eq (μ₁ μ₂ μ₃ κ₁ κ₂ κ₃ : ℝ) : vonMisesTripleConv μ₁ μ₂ μ₃ κ₁ κ₂ κ₃ =
    conv (conv (vonMises μ₁ κ₁) (vonMises μ₂ κ₂)) (vonMises μ₃ κ₃) := by
  funext x
  simp only [vonMisesTripleConv, conv]
  congr 1; funext φ
  rw [intervalIntegral.integral_mul_const]

lemma G_C (μ₁ μ₂ μ₃ κ₁ κ₂ κ₃ : ℝ) (n : ℤ) : C (vonMisesTripleConv μ₁ μ₂ μ₃ κ₁ κ₂ κ₃) n =
    C (vonMises μ₁ κ₁) n * C (vonMises μ₂ κ₂) n * C (vonMises μ₃ κ₃) n := by
  rw [G_eq, conv_C (conv_continuous (vonMises_continuous _ _) (vonMises_continuous _ _))
    (vonMises_continuous _ _) (vonMises_periodic _ _),
    conv_C (vonMises_continuous _ _) (vonMises_continuous _ _) (vonMises_periodic _ _)]

lemma partA (μ₁ μ₂ μ₃ κ₁ κ₂ κ₃ : ℝ) (b : ℝ) (hb : b = 2 * π) (hab : 0 < b) (n : ℤ) :
    fourierCoeffOn hab (fun x => (vonMisesTripleConv μ₁ μ₂ μ₃ κ₁ κ₂ κ₃ x : ℂ)) n =
        (((2 * Real.pi) ^ 2 * mixtureFourierCoeff κ₁ κ₂ κ₃ n.natAbs : ℝ) : ℂ) *
          Complex.exp (-((n : ℂ) * ((μ₁ + μ₂ + μ₃ : ℝ) : ℂ)) * Complex.I) := by
  rw [coeffOn_eq _ b hb hab, G_C, vonMises_C, vonMises_C, vonMises_C]
  have h1 : besselI 0 κ₁ ≠ 0 := (lt_of_lt_of_le one_pos (besselI_zero_ge_one κ₁)).ne'
  have h2 : besselI 0 κ₂ ≠ 0 := (lt_of_lt_of_le one_pos (besselI_zero_ge_one κ₂)).ne'
  have h3 : besselI 0 κ₃ ≠ 0 := (lt_of_lt_of_le one_pos (besselI_zero_ge_one κ₃)).ne'
  have hexp : Complex.exp (-((n : ℂ) * ((μ₁ + μ₂ + μ₃ : ℝ) : ℂ)) * Complex.I) =
      Complex.exp (-(n * μ₁) * I) * Complex.exp (-(n * μ₂) * I) * Complex.exp (-(n * μ₃) * I) := by
    rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring
  rw [hexp, mixtureFourierCoeff]
  have : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  push_cast
  field_simp

lemma M_nonneg {κ₁ κ₂ κ₃ : ℝ} (h1 : 0 ≤ κ₁) (h2 : 0 ≤ κ₂) (h3 : 0 ≤ κ₃) (n : ℕ) :
    0 ≤ mixtureFourierCoeff κ₁ κ₂ κ₃ n := by
  unfold mixtureFourierCoeff
  refine div_nonneg (mul_nonneg (mul_nonneg (besselI_nonneg n h1) (besselI_nonneg n h2))
    (besselI_nonneg n h3)) (mul_nonneg (by positivity) (mul_nonneg (mul_nonneg ?_ ?_) ?_)) <;>
  exact zero_le_one.trans (besselI_zero_ge_one _)

lemma besselI_le_const (n : ℕ) {κ : ℝ} (hκ : 0 ≤ κ) :
    besselI n κ ≤ Real.exp (κ / 2) * Real.exp (κ ^ 2 / 4) :=
  (besselI_le n hκ).trans (mul_le_mul_of_nonneg_right
    (Real.pow_div_factorial_le_exp _ (by positivity) n) (by positivity))

lemma M_summable {κ₁ κ₂ κ₃ : ℝ} (h1 : 0 ≤ κ₁) (h2 : 0 ≤ κ₂) (h3 : 0 ≤ κ₃) :
    Summable (fun n : ℕ => mixtureFourierCoeff κ₁ κ₂ κ₃ n) := by
  unfold mixtureFourierCoeff
  apply Summable.div_const
  set B : ℝ := Real.exp (κ₂ / 2) * Real.exp (κ₂ ^ 2 / 4) * (Real.exp (κ₃ / 2) * Real.exp (κ₃ ^ 2 / 4))
  have hs : Summable (fun n : ℕ => (κ₁ / 2) ^ n / (Nat.factorial n : ℝ) * Real.exp (κ₁ ^ 2 / 4) * B) :=
    ((Real.summable_pow_div_factorial (κ₁ / 2)).mul_right _).mul_right _
  refine Summable.of_nonneg_of_le (fun n => mul_nonneg (mul_nonneg (besselI_nonneg n h1)
    (besselI_nonneg n h2)) (besselI_nonneg n h3)) (fun n => ?_) hs
  rw [mul_assoc (besselI n κ₁)]
  exact mul_le_mul (besselI_le n h1) (mul_le_mul (besselI_le_const n h2) (besselI_le_const n h3)
    (besselI_nonneg n h3) (by positivity)) (mul_nonneg (besselI_nonneg n h2) (besselI_nonneg n h3))
    (by positivity)

lemma G_continuous (μ₁ μ₂ μ₃ κ₁ κ₂ κ₃ : ℝ) : Continuous (vonMisesTripleConv μ₁ μ₂ μ₃ κ₁ κ₂ κ₃) := by
  rw [G_eq]
  exact conv_continuous (conv_continuous (vonMises_continuous _ _) (vonMises_continuous _ _))
    (vonMises_continuous _ _)

lemma G_periodic (μ₁ μ₂ μ₃ κ₁ κ₂ κ₃ : ℝ) :
    Function.Periodic (vonMisesTripleConv μ₁ μ₂ μ₃ κ₁ κ₂ κ₃) (2 * π) := by
  rw [G_eq]
  exact conv_periodic (vonMises_periodic _ _)

lemma partB (μ₁ μ₂ μ₃ κ₁ κ₂ κ₃ : ℝ) (hκ₁ : 0 ≤ κ₁) (hκ₂ : 0 ≤ κ₂) (hκ₃ : 0 ≤ κ₃) (x : ℝ) :
    HasSum (fun i : ℤ => (2 * π) ^ 2 * mixtureFourierCoeff κ₁ κ₂ κ₃ i.natAbs *
      Real.cos ((i : ℝ) * (x - (μ₁ + μ₂ + μ₃)))) (vonMisesTripleConv μ₁ μ₂ μ₃ κ₁ κ₂ κ₃ x) := by
  have : Fact (0 < 2 * π) := ⟨Real.two_pi_pos⟩
  set Gc : ℝ → ℂ := fun x => (vonMisesTripleConv μ₁ μ₂ μ₃ κ₁ κ₂ κ₃ x : ℂ) with hGc
  have hper := G_periodic μ₁ μ₂ μ₃ κ₁ κ₂ κ₃
  have hGcont : Continuous Gc := Complex.continuous_ofReal.comp (G_continuous _ _ _ _ _ _)
  let F : C(AddCircle (2 * π), ℂ) := ⟨AddCircle.liftIco (2 * π) 0 Gc,
    AddCircle.liftIco_continuous (by simp only [hGc]; rw [hper 0]) hGcont.continuousOn⟩
  have hcoef : ∀ i : ℤ, fourierCoeff F i = (((2 * Real.pi) ^ 2 * mixtureFourierCoeff κ₁ κ₂ κ₃ i.natAbs : ℝ) : ℂ) *
      Complex.exp (-((i : ℂ) * ((μ₁ + μ₂ + μ₃ : ℝ) : ℂ)) * Complex.I) := by
    intro i
    rw [show fourierCoeff F i = fourierCoeff (AddCircle.liftIco (2 * π) 0 Gc) i from rfl,
      fourierCoeff_liftIco_eq]
    exact partA μ₁ μ₂ μ₃ κ₁ κ₂ κ₃ _ (zero_add _) _ i
  have hnorm : ∀ i : ℤ, ‖fourierCoeff F i‖ = (2 * π) ^ 2 * mixtureFourierCoeff κ₁ κ₂ κ₃ i.natAbs := by
    intro i
    rw [hcoef, norm_mul, show -((i : ℂ) * ((μ₁ + μ₂ + μ₃ : ℝ) : ℂ)) * Complex.I =
      ((-(i * (μ₁ + μ₂ + μ₃)) : ℝ) : ℂ) * I by push_cast; ring, Complex.norm_exp_ofReal_mul_I,
      mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg]
    exact mul_nonneg (by positivity) (M_nonneg hκ₁ hκ₂ hκ₃ _)
  have hMs := M_summable hκ₁ hκ₂ hκ₃
  have hsumZ : Summable (fun i : ℤ => (2 * π) ^ 2 * mixtureFourierCoeff κ₁ κ₂ κ₃ i.natAbs) := by
    apply Summable.of_nat_of_neg
    · simpa using hMs.mul_left ((2 * π) ^ 2)
    · simpa using hMs.mul_left ((2 * π) ^ 2)
  have hsum : Summable (fourierCoeff F) := Summable.of_norm_bounded hsumZ (fun i => (hnorm i).le)
  have hps := has_pointwise_sum_fourier_series_of_summable hsum (x : AddCircle (2 * π))
  have hFx : F (x : AddCircle (2 * π)) = Gc x := by
    have hx' : (((toIcoMod Real.two_pi_pos 0 x : ℝ)) : AddCircle (2 * π)) = (x : AddCircle (2 * π)) := by
      rw [← self_sub_toIcoDiv_zsmul Real.two_pi_pos 0 x]
      rw [AddCircle.coe_sub, AddCircle.coe_zsmul, AddCircle.coe_period, smul_zero, sub_zero]
    show AddCircle.liftIco (2 * π) 0 Gc (x : AddCircle (2 * π)) = Gc x
    rw [← hx', AddCircle.liftIco_coe_apply (toIcoMod_mem_Ico _ _ _)]
    simp only [hGc]
    rw [← self_sub_toIcoDiv_zsmul Real.two_pi_pos 0 x, hper.sub_zsmul_eq]
  rw [hFx] at hps
  have hre := Complex.reCLM.hasSum hps
  simp only [Complex.reCLM_apply, hGc, Complex.ofReal_re] at hre
  refine hre.congr_fun (fun i => ?_)
  have key : fourierCoeff F i • fourier i (x : AddCircle (2 * π)) =
      (((2 * Real.pi) ^ 2 * mixtureFourierCoeff κ₁ κ₂ κ₃ i.natAbs : ℝ) : ℂ) *
        Complex.exp (((i * (x - (μ₁ + μ₂ + μ₃)) : ℝ) : ℂ) * I) := by
    rw [hcoef, fourier_coe_apply, smul_eq_mul, mul_assoc, ← Complex.exp_add]
    congr 2
    have : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    push_cast; field_simp; ring
  rw [key, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]

end VMTripleConv

open Arxiv1909_04681 in
theorem solution (μ₁ μ₂ μ₃ κ₁ κ₂ κ₃ : ℝ)
    (hκ₁ : 0 ≤ κ₁) (hκ₂ : 0 ≤ κ₂) (hκ₃ : 0 ≤ κ₃) :
    (∀ n : ℤ,
      fourierCoeffOn Real.two_pi_pos (fun x => (vonMisesTripleConv μ₁ μ₂ μ₃ κ₁ κ₂ κ₃ x : ℂ)) n =
        (((2 * Real.pi) ^ 2 * mixtureFourierCoeff κ₁ κ₂ κ₃ n.natAbs : ℝ) : ℂ) *
          Complex.exp (-((n : ℂ) * ((μ₁ + μ₂ + μ₃ : ℝ) : ℂ)) * Complex.I)) ∧
    (∀ x : ℝ,
      Summable (fun n : ℕ => mixtureFourierCoeff κ₁ κ₂ κ₃ (n + 1) *
        (2 * Real.cos (((n + 1 : ℕ) : ℝ) * (x - (μ₁ + μ₂ + μ₃))))) ∧
      vonMisesTripleConv μ₁ μ₂ μ₃ κ₁ κ₂ κ₃ x = (2 * Real.pi) ^ 2 * mixtureDensity μ₁ μ₂ μ₃ κ₁ κ₂ κ₃ x) := by
  refine ⟨fun n => VMTripleConv.partA μ₁ μ₂ μ₃ κ₁ κ₂ κ₃ _ rfl _ n, fun x => ?_⟩
  have hv := VMTripleConv.partB μ₁ μ₂ μ₃ κ₁ κ₂ κ₃ hκ₁ hκ₂ hκ₃ x
  set c0 := μ₁ + μ₂ + μ₃ with hc0
  set w : ℕ → ℝ := fun n => (2 * Real.pi) ^ 2 * mixtureFourierCoeff κ₁ κ₂ κ₃ n *
    Real.cos ((n : ℝ) * (x - c0)) with hw
  have hsplit := hv.nat_add_neg_add_one
  have e1 : (fun n : ℕ => (2 * Real.pi) ^ 2 * mixtureFourierCoeff κ₁ κ₂ κ₃ ((n : ℤ).natAbs) *
        Real.cos (((n : ℤ) : ℝ) * (x - c0)) +
      (2 * Real.pi) ^ 2 * mixtureFourierCoeff κ₁ κ₂ κ₃ ((-((n : ℤ) + 1)).natAbs) *
        Real.cos (((-((n : ℤ) + 1) : ℤ) : ℝ) * (x - c0))) = fun n => w n + w (n + 1) := by
    funext n
    simp only [hw]
    congr 1
    have : (-((n : ℤ) + 1)).natAbs = n + 1 := by omega
    rw [this]
    congr 1
    rw [show (((-((n : ℤ) + 1) : ℤ) : ℝ) * (x - c0)) = -(((n + 1 : ℕ) : ℝ) * (x - c0)) by
      push_cast; ring, Real.cos_neg]
  rw [e1] at hsplit
  have hMs := VMTripleConv.M_summable hκ₁ hκ₂ hκ₃
  have hws : Summable w := by
    refine Summable.of_norm_bounded (hMs.mul_left ((2 * Real.pi) ^ 2)) (fun n => ?_)
    simp only [hw, Real.norm_eq_abs, abs_mul]
    rw [abs_of_nonneg (by positivity), abs_of_nonneg (VMTripleConv.M_nonneg hκ₁ hκ₂ hκ₃ n)]
    exact mul_le_of_le_one_right (mul_nonneg (by positivity) (VMTripleConv.M_nonneg hκ₁ hκ₂ hκ₃ n))
      (Real.abs_cos_le_one _)
  have hA := hws.hasSum
  have hA1 := (hasSum_nat_add_iff' 1).mpr hA
  have huniq := hsplit.unique (hA.add hA1)
  simp only [Finset.range_one, Finset.sum_singleton] at huniq hA1
  have hterm : (fun n : ℕ => mixtureFourierCoeff κ₁ κ₂ κ₃ (n + 1) *
      (2 * Real.cos (((n + 1 : ℕ) : ℝ) * (x - c0)))) =
      fun n => (2 / (2 * Real.pi) ^ 2) * w (n + 1) := by
    funext n
    simp only [hw]
    have : (Real.pi) ≠ 0 := Real.pi_ne_zero
    field_simp
  have hT := hA1.mul_left (2 / (2 * Real.pi) ^ 2)
  rw [← hterm] at hT
  refine ⟨hT.summable, ?_⟩
  rw [mixtureDensity, ← hc0, hT.tsum_eq, huniq]
  have hM0 : mixtureFourierCoeff κ₁ κ₂ κ₃ 0 = 1 / (2 * Real.pi) ^ 3 := by
    unfold mixtureFourierCoeff
    have h1 := (lt_of_lt_of_le one_pos (VMTripleConv.besselI_zero_ge_one κ₁)).ne'
    have h2 := (lt_of_lt_of_le one_pos (VMTripleConv.besselI_zero_ge_one κ₂)).ne'
    have h3 := (lt_of_lt_of_le one_pos (VMTripleConv.besselI_zero_ge_one κ₃)).ne'
    field_simp
  have hw0 : w 0 = (2 * Real.pi) ^ 2 * (1 / (2 * Real.pi) ^ 3) := by
    simp only [hw, hM0, Nat.cast_zero, zero_mul, Real.cos_zero, mul_one]
  rw [hw0]
  generalize ∑' b, w b = A
  have : (Real.pi) ≠ 0 := Real.pi_ne_zero
  field_simp
  ring
