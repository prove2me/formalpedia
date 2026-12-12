-- Prove2me | solution 1 for SymBoolFunc.testGFTilde_bound_far
-- status  : ACCEPTED   (prove)
-- author  : @Chengu Wang
-- created : 2026-12-12T20:52:53.796049+00:00
-- url     : https://prove2.me/submissions/3d570802-39b7-43ca-8f18-aa741ca10e6d

import Mathlib
import Definitions.hex_47.hex_94.Def_SymBoolFunc_Basic
import Definitions.hex_38.hex_e7.Def_SymBoolFunc_Moments
import Definitions.hex_42.hex_d2.Def_SymBoolFunc_Cube
import Definitions.hex_87.hex_21.Def_SymBoolFunc_Multilinear
import Definitions.hex_38.hex_90.Def_SymBoolFunc_Degree
import Definitions.hex_7c.hex_80.Def_SymBoolFunc_BinomialTransform
import Definitions.hex_b0.hex_d4.Def_SymBoolFunc_DegreeMoments
import Definitions.hex_8b.hex_f0.Def_SymBoolFunc_BinomialTilt
import Definitions.hex_18.hex_a6.Def_SymBoolFunc_BinomialWeights
import Definitions.hex_71.hex_b6.Def_SymBoolFunc_Coordinates
import Definitions.hex_98.hex_4c.Def_SymBoolFunc_StandingParameters
import Definitions.hex_3f.hex_7c.Def_SymBoolFunc_HankelRank
import Definitions.hex_f8.hex_27.Def_SymBoolFunc_FiniteRecurrence
import Definitions.hex_cf.hex_7a.Def_SymBoolFunc_TwoSidedRecurrence
import Definitions.hex_97.hex_af.Def_SymBoolFunc_SequencePolynomial
import Definitions.hex_34.hex_21.Def_SymBoolFunc_MinimalPolynomial
import Definitions.hex_62.hex_9b.Def_SymBoolFunc_CircleCoefficients
import Definitions.hex_f5.hex_8c.Def_SymBoolFunc_FlatWindow
import Definitions.hex_4d.hex_bd.Def_SymBoolFunc_FlatteningPolynomial
import Definitions.hex_ea.hex_38.Def_SymBoolFunc_DeterminantSize
import Definitions.hex_e5.hex_2c.Def_SymBoolFunc_AsymptoticParameters
import Definitions.hex_f9.hex_b9.Def_SymBoolFunc_CentralRationalStructure
import Definitions.hex_f8.hex_c3.Def_SymBoolFunc_CentralRecurrenceTheorem
import Definitions.hex_ca.hex_9d.Def_SymBoolFunc_AgreementInterval
import Definitions.hex_b9.hex_ef.Def_SymBoolFunc_AnalyticCircleSeries
import Definitions.hex_62.hex_2a.Def_SymBoolFunc_Companion
import Definitions.hex_24.hex_f3.Def_SymBoolFunc_CoefficientNorm
import Definitions.hex_ab.hex_57.Def_SymBoolFunc_ConfluentProducts
import Definitions.hex_f7.hex_3d.Def_SymBoolFunc_CyclotomicFactorization
import Definitions.hex_aa.hex_09.Def_SymBoolFunc_PadicBounds
import Definitions.hex_e6.hex_69.Def_SymBoolFunc_RecurrenceArithmetic
import Definitions.hex_09.hex_6a.Def_SymBoolFunc_AngularCount
import Definitions.hex_20.hex_b5.Def_SymBoolFunc_RationalCoeff
import Definitions.hex_2f.hex_0a.Def_SymBoolFunc_CoefficientHilbertSpace
import Definitions.hex_d8.hex_a9.Def_SymBoolFunc_ModelSpace
import Definitions.hex_4f.hex_ec.Def_SymBoolFunc_Prediction
import Definitions.hex_65.hex_ad.Def_SymBoolFunc_RationalFilter
import Definitions.hex_e5.hex_8c.Def_SymBoolFunc_Separation
import Definitions.hex_8e.hex_e9.Def_SymBoolFunc_Heights
import Definitions.hex_f3.hex_33.Def_SymBoolFunc_CircleWeights
import Definitions.hex_0b.hex_01.Def_SymBoolFunc_ContourIdentity
import Definitions.hex_d4.hex_6e.Def_SymBoolFunc_AveragedRays
import Definitions.hex_b2.hex_1e.Def_SymBoolFunc_FarSector
import Theorems.hex_c0.hex_ff.Thm_SymBoolFunc_monotone_weight
import Theorems.hex_28.hex_4e.Thm_SymBoolFunc_natDegree_binTransform

section

namespace SymBoolFunc

open Polynomial Finset

/-- Lemma `lem:binomial-transform`(b): `S_f(z) = (1-z)^n (B f)(x(z))` for `z ≠ 1`. -/
theorem testGF_eval {n : ℕ} (hn : 0 < n) (f : ℂ[X]) {z : ℂ} (hz : z ≠ 1) :
    (testGF n f).eval z = (1 - z) ^ n * (binTransform n f).eval (xCoord n z) := by
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have hz' : (1 : ℂ) - z ≠ 0 := sub_ne_zero.mpr (Ne.symm hz)
  have h1 : 1 / (2 * n : ℂ) * (n - xCoord n z) = -z / (1 - z) := by
    unfold xCoord; field_simp; ring
  have h2 : 1 / (2 * n : ℂ) * (n + xCoord n z) = 1 / (1 - z) := by
    unfold xCoord; field_simp; ring
  simp only [testGF, binTransform, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X, eval_sub,
    eval_add, h1, h2, mul_sum]
  apply sum_congr rfl
  intro k hk
  have hk' : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
  have hsplit : (1 - z) ^ n = (1 - z) ^ k * (1 - z) ^ (n - k) := by
    rw [← pow_add, Nat.add_sub_cancel' hk']
  rw [hsplit, div_pow, div_pow, one_pow]
  field_simp
  rw [neg_pow]
  ring

end SymBoolFunc

end

section

namespace SymBoolFunc

open Complex
open scoped Real

/-- The weight `s(ζ) = (2 (cosh ρ + cos θ))^{1/2}` of Lemma `lem:coordinates-near-minus-one`(c). -/
noncomputable def weightS (ζ : ℂ) : ℝ := Real.sqrt (2 * (Real.cosh ζ.re + Real.cos ζ.im))

theorem tanh_half_eq {ζ : ℂ} (h : Complex.exp ζ + 1 ≠ 0) :
    Complex.tanh (ζ / 2) = (Complex.exp ζ - 1) / (Complex.exp ζ + 1) := by
  have he : Complex.exp ζ = Complex.exp (ζ / 2) ^ 2 := by
    rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have hc : Complex.cosh (ζ / 2) ≠ 0 := by
    rw [Complex.cosh]
    intro hc
    apply h
    have h2 : Complex.exp (ζ / 2) + Complex.exp (-(ζ / 2)) = 0 := by
      linear_combination 2 * hc
    rw [he]
    have : Complex.exp (-(ζ / 2)) * Complex.exp (ζ / 2) = 1 := by
      rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
    linear_combination Complex.exp (ζ / 2) * h2 - this
  rw [Complex.tanh_eq_sinh_div_cosh, div_eq_div_iff hc h, Complex.sinh, Complex.cosh, he]
  have : Complex.exp (-(ζ / 2)) * Complex.exp (ζ / 2) = 1 := by
    rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
  linear_combination (-Complex.exp (ζ / 2)) * this

theorem normSq_exp_add_one (ζ : ℂ) :
    Complex.normSq (Complex.exp ζ + 1) =
      Real.exp ζ.re * (2 * (Real.cosh ζ.re + Real.cos ζ.im)) := by
  rw [Complex.normSq_apply]
  simp only [Complex.add_re, Complex.add_im, Complex.exp_re, Complex.exp_im, Complex.one_re,
    Complex.one_im, add_zero, Real.cosh_eq]
  have h := Real.sin_sq_add_cos_sq ζ.im
  have he : Real.exp ζ.re * Real.exp (-ζ.re) = 1 := by rw [← Real.exp_add]; simp
  linear_combination Real.exp ζ.re ^ 2 * h - he

theorem normSq_exp_sub_one (ζ : ℂ) :
    Complex.normSq (Complex.exp ζ - 1) =
      Real.exp ζ.re * (2 * (Real.cosh ζ.re - Real.cos ζ.im)) := by
  rw [Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.sub_im, Complex.exp_re, Complex.exp_im, Complex.one_re,
    Complex.one_im, sub_zero, Real.cosh_eq]
  have h := Real.sin_sq_add_cos_sq ζ.im
  have he : Real.exp ζ.re * Real.exp (-ζ.re) = 1 := by rw [← Real.exp_add]; simp
  linear_combination Real.exp ζ.re ^ 2 * h - he

theorem norm_exp_sub_two_le {x : ℂ} (hx : ‖x‖ ≤ 1) :
    ‖Complex.exp x - (1 + x)‖ ≤ 3 / 4 * ‖x‖ ^ 2 := by
  have h := Complex.exp_bound hx (n := 2) (by norm_num)
  simp only [Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton, pow_zero,
    Nat.factorial_zero, Nat.cast_one, ne_eq, one_ne_zero, not_false_eq_true, div_self, pow_one,
    Nat.factorial_one, div_one, Nat.succ_eq_add_one, Nat.reduceAdd, Nat.cast_ofNat,
    Nat.factorial_two, mul_inv_rev] at h
  calc _ = ‖Complex.exp x - (1 + x)‖ := rfl
    _ ≤ ‖x‖ ^ 2 * (3 * (2⁻¹ * 2⁻¹)) := by convert h using 2
    _ = 3 / 4 * ‖x‖ ^ 2 := by ring

theorem norm_exp_sub_three_le {x : ℂ} (hx : ‖x‖ ≤ 1) :
    ‖Complex.exp x - (1 + x + x ^ 2 / 2)‖ ≤ 2 / 9 * ‖x‖ ^ 3 := by
  have h := Complex.exp_bound hx (n := 3) (by norm_num)
  simp only [Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton, pow_zero,
    Nat.factorial, Nat.cast_one, ne_eq, one_ne_zero, not_false_eq_true, div_self, pow_one,
    Nat.succ_eq_add_one, zero_add, mul_one, div_one, Nat.reduceAdd, Nat.cast_ofNat, Nat.reduceMul,
    mul_inv_rev] at h
  calc _ ≤ ‖x‖ ^ 3 * (4 * ((2 : ℝ) * 3)⁻¹ * 3⁻¹) := by convert h using 2; ring
    _ = 2 / 9 * ‖x‖ ^ 3 := by ring

theorem norm_sinh_sub_self_le {w : ℂ} (hw : ‖w‖ ≤ 1) :
    ‖Complex.sinh w - w‖ ≤ 2 / 9 * ‖w‖ ^ 3 := by
  have h1 := norm_exp_sub_three_le hw
  have h2 := norm_exp_sub_three_le (x := -w) (by rwa [norm_neg])
  rw [norm_neg] at h2
  have he : Complex.sinh w - w =
      ((Complex.exp w - (1 + w + w ^ 2 / 2)) -
        (Complex.exp (-w) - (1 + -w + (-w) ^ 2 / 2))) / 2 := by
    rw [Complex.sinh]; ring
  rw [he, norm_div, Complex.norm_two]
  calc _ ≤ (‖Complex.exp w - (1 + w + w ^ 2 / 2)‖ +
        ‖Complex.exp (-w) - (1 + -w + (-w) ^ 2 / 2)‖) / 2 := by
        gcongr; exact norm_sub_le _ _
    _ ≤ (2 / 9 * ‖w‖ ^ 3 + 2 / 9 * ‖w‖ ^ 3) / 2 := by gcongr
    _ = 2 / 9 * ‖w‖ ^ 3 := by ring

theorem norm_cosh_sub_one_le {w : ℂ} (hw : ‖w‖ ≤ 1) :
    ‖Complex.cosh w - 1‖ ≤ 3 / 4 * ‖w‖ ^ 2 := by
  have h1 := norm_exp_sub_two_le hw
  have h2 := norm_exp_sub_two_le (x := -w) (by rwa [norm_neg])
  rw [norm_neg] at h2
  have he : Complex.cosh w - 1 =
      ((Complex.exp w - (1 + w)) + (Complex.exp (-w) - (1 + -w))) / 2 := by
    rw [Complex.cosh]; ring
  rw [he, norm_div, Complex.norm_two]
  calc _ ≤ (‖Complex.exp w - (1 + w)‖ + ‖Complex.exp (-w) - (1 + -w)‖) / 2 := by
        gcongr; exact norm_add_le _ _
    _ ≤ (3 / 4 * ‖w‖ ^ 2 + 3 / 4 * ‖w‖ ^ 2) / 2 := by gcongr
    _ = 3 / 4 * ‖w‖ ^ 2 := by ring

/-- Lemma `lem:coordinates-near-minus-one`(b), first claim (in the form used later):
`|tanh w| ≤ |w|(1 + |w|²)` for `|w| ≤ 1/8`. -/
theorem norm_tanh_le {w : ℂ} (hw : ‖w‖ ≤ 1 / 8) : ‖Complex.tanh w‖ ≤ ‖w‖ * (1 + ‖w‖ ^ 2) := by
  set r := ‖w‖
  have hr0 : 0 ≤ r := norm_nonneg _
  have hc := norm_cosh_sub_one_le (hw.trans (by norm_num))
  have hs := norm_sinh_sub_self_le (hw.trans (by norm_num))
  have hC : 1 - 3 / 4 * r ^ 2 ≤ ‖Complex.cosh w‖ := by
    have := norm_sub_norm_le (1 : ℂ) (Complex.cosh w)
    rw [norm_one, norm_sub_rev] at this
    linarith
  have hS : ‖Complex.sinh w‖ ≤ r + 2 / 9 * r ^ 3 := by
    have := norm_le_norm_add_norm_sub' (Complex.sinh w) w
    linarith
  have hpos : 0 < 1 - 3 / 4 * r ^ 2 := by nlinarith
  rw [Complex.tanh_eq_sinh_div_cosh, norm_div, div_le_iff₀ (hpos.trans_le hC)]
  calc ‖Complex.sinh w‖ ≤ r + 2 / 9 * r ^ 3 := hS
    _ ≤ r * (1 + r ^ 2) * (1 - 3 / 4 * r ^ 2) := by
        have h1 : 0 ≤ 1 / 36 - 3 / 4 * r ^ 2 := by nlinarith
        have h2 : 0 ≤ r ^ 3 := by positivity
        nlinarith [mul_nonneg h2 h1]
    _ ≤ r * (1 + r ^ 2) * ‖Complex.cosh w‖ := by gcongr

theorem weightS_sq (ζ : ℂ) : weightS ζ ^ 2 = 2 * (Real.cosh ζ.re + Real.cos ζ.im) := by
  rw [weightS, Real.sq_sqrt]
  nlinarith [Real.one_le_cosh ζ.re, Real.neg_one_le_cos ζ.im]

theorem cosh_le_one_add_sq {τ : ℝ} (hτ : |τ| ≤ 1) : Real.cosh τ ≤ 1 + τ ^ 2 := by
  have h1 := Real.cosh_le_exp_half_sq τ
  have h2 := Real.exp_bound (x := τ ^ 2 / 2)
    (by rw [abs_of_nonneg (by positivity)]; nlinarith [abs_nonneg τ, sq_abs τ]) (n := 1)
    (by norm_num)
  simp only [Finset.range_one, Finset.sum_singleton, pow_zero, Nat.factorial_zero, Nat.cast_one,
    ne_eq, one_ne_zero, not_false_eq_true, div_self, pow_one, Nat.succ_eq_add_one, Nat.reduceAdd,
    Nat.cast_ofNat, Nat.factorial_one, mul_one, div_one] at h2
  rw [abs_le] at h2
  have : |τ ^ 2 / 2| = τ ^ 2 / 2 := abs_of_nonneg (by positivity)
  rw [this] at h2
  linarith [h2.2]

/-- Lemma `lem:angles-and-weights`(b). -/
theorem weightS_pow_le_of_far (n : ℕ) {ρ θ τ α : ℝ} (hρ : |ρ| ≤ τ) (hτ : τ ≤ 1)
    (hα0 : 0 ≤ α) (hα : α ≤ π / 2) (hθ1 : α ≤ |θ|) (hθ2 : |θ| ≤ π) :
    weightS ⟨ρ, θ⟩ ^ n ≤ (2 * Real.cos (α / 2)) ^ n * Real.exp (n * τ ^ 2 / 2) := by
  have hτ0 : 0 ≤ τ := (abs_nonneg ρ).trans hρ
  have hcosh : Real.cosh ρ ≤ 1 + τ ^ 2 := by
    calc Real.cosh ρ ≤ Real.cosh τ := Real.cosh_le_cosh.mpr (by rwa [abs_of_nonneg hτ0])
      _ ≤ 1 + τ ^ 2 := cosh_le_one_add_sq (by rwa [abs_of_nonneg hτ0])
  have hcos : Real.cos θ ≤ Real.cos α := by
    rw [← Real.cos_abs θ]
    exact Real.cos_le_cos_of_nonneg_of_le_pi hα0 hθ2 hθ1
  have hc : Real.cos α = 2 * Real.cos (α / 2) ^ 2 - 1 := by
    rw [Real.cos_sq (α / 2)]; ring_nf
  have hhalf : 1 / 2 ≤ Real.cos (α / 2) ^ 2 := by
    have : Real.cos (π / 4) ≤ Real.cos (α / 2) :=
      Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_pos]) (by linarith)
    rw [Real.cos_pi_div_four] at this
    have hs : (Real.sqrt 2 / 2) ^ 2 = 1 / 2 := by
      rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
    nlinarith [Real.sqrt_nonneg 2]
  have hc2pos : 0 ≤ Real.cos (α / 2) :=
    (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩).le
  have hsq : weightS ⟨ρ, θ⟩ ^ 2 ≤ (2 * Real.cos (α / 2) * Real.exp (τ ^ 2 / 2)) ^ 2 := by
    rw [weightS_sq]
    simp only
    have he : 1 + τ ^ 2 ≤ Real.exp (τ ^ 2) := by linarith [Real.add_one_le_exp (τ ^ 2)]
    have he2 : Real.exp (τ ^ 2 / 2) ^ 2 = Real.exp (τ ^ 2) := by
      rw [← Real.exp_nat_mul]; ring_nf
    rw [mul_pow, he2]
    nlinarith [mul_le_mul_of_nonneg_left he (by positivity : (0 : ℝ) ≤ 4 * Real.cos (α / 2) ^ 2)]
  have hle : weightS ⟨ρ, θ⟩ ≤ 2 * Real.cos (α / 2) * Real.exp (τ ^ 2 / 2) :=
    (pow_le_pow_iff_left₀ (Real.sqrt_nonneg _) (by positivity) two_ne_zero).mp hsq
  calc weightS ⟨ρ, θ⟩ ^ n ≤ (2 * Real.cos (α / 2) * Real.exp (τ ^ 2 / 2)) ^ n :=
        pow_le_pow_left₀ (Real.sqrt_nonneg _) hle n
    _ = (2 * Real.cos (α / 2)) ^ n * Real.exp (n * τ ^ 2 / 2) := by
        rw [mul_pow, ← Real.exp_nat_mul]; ring_nf

/-- Equation `eq:coordinate-tanh`: `x_λ = -n tanh(ζ/2)` for `λ = -e^ζ ≠ 1`. -/
theorem xCoord_neg_exp (n : ℕ) {ζ : ℂ} (h : -Complex.exp ζ ≠ 1) :
    xCoord n (-Complex.exp ζ) = -(n : ℂ) * Complex.tanh (ζ / 2) := by
  have h1 : Complex.exp ζ + 1 ≠ 0 := by
    intro h'; apply h; linear_combination -h'
  have h2 : (1 : ℂ) - -Complex.exp ζ ≠ 0 := by rw [sub_neg_eq_add, add_comm]; exact h1
  rw [tanh_half_eq h1, xCoord]
  field_simp
  ring

/-- Lemma `lem:coordinates-near-minus-one`(b), second claim. -/
theorem norm_tanh_half_sq {ζ : ℂ} (h : -Complex.exp ζ ≠ 1) :
    ‖Complex.tanh (ζ / 2)‖ ^ 2 =
      (Real.cosh ζ.re - Real.cos ζ.im) / (Real.cosh ζ.re + Real.cos ζ.im) := by
  have h1 : Complex.exp ζ + 1 ≠ 0 := by
    intro h'; apply h; linear_combination -h'
  rw [tanh_half_eq h1, norm_div, div_pow, Complex.sq_norm, Complex.sq_norm, normSq_exp_sub_one,
    normSq_exp_add_one]
  have he : 0 < Real.exp ζ.re := Real.exp_pos _
  rw [mul_div_mul_left _ _ he.ne']
  field_simp

/-- Lemma `lem:coordinates-near-minus-one`(c): `|1-λ|^2 = e^ρ s(ζ)^2`. -/
theorem norm_one_add_exp_sq (ζ : ℂ) :
    ‖1 - -Complex.exp ζ‖ ^ 2 = Real.exp ζ.re * weightS ζ ^ 2 := by
  rw [sub_neg_eq_add, add_comm, Complex.sq_norm, normSq_exp_add_one, weightS_sq]

theorem norm_one_add_exp (ζ : ℂ) :
    ‖1 - -Complex.exp ζ‖ = Real.exp (ζ.re / 2) * weightS ζ := by
  have h := norm_one_add_exp_sq ζ
  have hs : 0 ≤ weightS ζ := Real.sqrt_nonneg _
  have he : Real.exp ζ.re = Real.exp (ζ.re / 2) ^ 2 := by
    rw [← Real.exp_nat_mul]; ring_nf
  rw [he, ← mul_pow] at h
  exact (pow_left_inj₀ (norm_nonneg _) (by positivity) two_ne_zero).mp h

end SymBoolFunc

end

section

namespace SymBoolFunc

open Polynomial Finset

theorem natDegree_testGF_le (n : ℕ) (f : ℂ[X]) : (testGF n f).natDegree ≤ n := by
  rw [testGF]
  refine natDegree_sum_le_of_forall_le _ _ fun k hk ↦ ?_
  exact (natDegree_C_mul_X_pow_le _ _).trans (Nat.lt_succ_iff.mp (mem_range.mp hk))

end SymBoolFunc

end

section

namespace SymBoolFunc

open Polynomial Finset

theorem sq_norm_eq_re_im (w : ℂ) : ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]; ring

/-- The parallelogram identity `eq:parallelogram-identity` at any `z ≠ 1`. -/
theorem parallelogram_identity {n : ℕ} (hn : 0 < n) {z : ℂ} (hz1 : z ≠ 1) :
    ‖1 - z‖ ^ 2 * (1 + ‖xCoord n z‖ ^ 2 / (n : ℝ) ^ 2) = 2 * (1 + ‖z‖ ^ 2) := by
  have hz1' : (1 - z) ≠ 0 := sub_ne_zero.mpr (Ne.symm hz1)
  have hd : 0 < ‖1 - z‖ := norm_pos_iff.mpr hz1'
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hx : ‖xCoord n z‖ = n * ‖1 + z‖ / ‖1 - z‖ := by
    rw [xCoord, norm_div, norm_mul, Complex.norm_natCast]
  rw [hx]
  field_simp
  rw [sq_norm_eq_re_im, sq_norm_eq_re_im, sq_norm_eq_re_im]
  simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, Complex.add_re,
    Complex.add_im]
  ring

theorem norm_one_sub_pow_eq {n : ℕ} (hn : 0 < n) {z : ℂ} (hz1 : z ≠ 1) :
    ‖1 - z‖ ^ n = Real.sqrt (2 * (1 + ‖z‖ ^ 2)) ^ n *
      (Real.sqrt (1 + ‖xCoord n z‖ ^ 2 / (n : ℝ) ^ 2) ^ n)⁻¹ := by
  have hp := parallelogram_identity hn hz1
  have hpos : 0 < 1 + ‖xCoord n z‖ ^ 2 / (n : ℝ) ^ 2 := by positivity
  have : ‖1 - z‖ = Real.sqrt (2 * (1 + ‖z‖ ^ 2)) /
      Real.sqrt (1 + ‖xCoord n z‖ ^ 2 / (n : ℝ) ^ 2) := by
    rw [← hp, Real.sqrt_mul (by positivity), Real.sqrt_sq (norm_nonneg _), mul_div_assoc,
      div_self (Real.sqrt_pos.mpr hpos).ne', mul_one]
  rw [this, div_pow, div_eq_mul_inv]

/-- Lemma `lem:monotone-weight` in comparison form: at a point `ν'` of the same modulus whose
coordinate is smaller and lies in the disk of radius `x₀`. -/
theorem monotone_weight_compare {n D : ℕ} (hn : 0 < n) (G : ℂ[X]) (hG : G.natDegree ≤ D)
    {Γ x₀ : ℝ} (hx₀ : 0 < x₀) (hx₀n : x₀ ≤ n) (hD : (D : ℝ) ≤ x₀ ^ 2 / (2 * n))
    (hbound : ∀ x : ℂ, ‖x‖ ≤ x₀ → ‖G.eval x‖ ≤ Γ) {ν ν' : ℂ} (hν : ν ≠ 1) (hν' : ν' ≠ 1)
    (hnorm : ‖ν'‖ = ‖ν‖) (hx : ‖xCoord n ν'‖ ≤ ‖xCoord n ν‖) (hx₀' : ‖xCoord n ν'‖ ≤ x₀) :
    ‖(1 - ν) ^ n * G.eval (xCoord n ν)‖ ≤ Γ * ‖1 - ν'‖ ^ n := by
  obtain ⟨h1, h2, -⟩ := monotone_weight hn G hG hx₀ hx₀n hD hbound
  have hΓ : 0 ≤ Γ := (norm_nonneg _).trans (hbound 0 (by simpa using hx₀.le))
  refine (h1 ν hν).trans ?_
  have hW := h2 (Set.mem_Ici.mpr (norm_nonneg _)) (Set.mem_Ici.mpr (norm_nonneg _)) hx
  have hmax : max 1 (‖xCoord n ν'‖ / x₀) = 1 := max_eq_left ((div_le_one hx₀).mpr hx₀')
  rw [norm_one_sub_pow_eq hn hν', hnorm]
  calc Γ * Real.sqrt (2 * (1 + ‖ν‖ ^ 2)) ^ n * monoWeight n D x₀ ‖xCoord n ν‖
      ≤ Γ * Real.sqrt (2 * (1 + ‖ν‖ ^ 2)) ^ n * monoWeight n D x₀ ‖xCoord n ν'‖ :=
        mul_le_mul_of_nonneg_left hW (by positivity)
    _ = _ := by rw [monoWeight, hmax, one_pow, mul_one]; ring

end SymBoolFunc

end

section

namespace SymBoolFunc

open Finset
open scoped ComplexConjugate Real

theorem angDist_le_pi (x : ℝ) : angDist x ≤ π := Complex.abs_arg_le_pi _

open MeasureTheory

end SymBoolFunc

end

section

namespace SymBoolFunc

open Filter Polynomial Finset
open scoped Real Interval ComplexConjugate

theorem norm_eval_le_polyDiskNorm (G : ℂ[X]) {r : ℝ} {x : ℂ} (hx : ‖x‖ ≤ r) :
    ‖G.eval x‖ ≤ polyDiskNorm G r := by
  refine le_csSup ?_ ⟨x, by simpa using hx, rfl⟩
  exact (isCompact_closedBall 0 r).bddAbove_image
    (G.continuous.norm).continuousOn

theorem cos_eq_cos_angDist (θ : ℝ) : Real.cos θ = Real.cos (angDist θ) := by
  unfold angDist
  rw [Real.cos_abs, Complex.cos_arg (Complex.exp_ne_zero _), Complex.norm_exp_ofReal_mul_I,
    div_one, Complex.exp_ofReal_mul_I_re]

theorem testGFTilde_eq {n : ℕ} (f : ℂ[X]) {z : ℂ} (hz : z ≠ 0) :
    testGFTilde n f z = z ^ ((n / 2 : ℕ) : ℤ) * (testGF n f).eval z⁻¹ := by
  rw [testGFTilde, eval_eq_sum_range' (Nat.lt_succ_of_le (natDegree_testGF_le n f)), mul_sum]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [zpow_sub₀ hz, zpow_natCast, zpow_natCast, inv_pow]
  ring

theorem cosh_add_cos_pos {ξ : ℂ} (h : -Complex.exp ξ ≠ 1) :
    0 < Real.cosh ξ.re + Real.cos ξ.im := by
  have h1 := norm_one_add_exp_sq ξ
  have h2 : 0 < ‖1 - -Complex.exp ξ‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm h))
  rw [weightS_sq] at h1
  have h3 : 0 < Real.exp ξ.re * (2 * (Real.cosh ξ.re + Real.cos ξ.im)) := by
    rw [← h1]; positivity
  have h4 := Real.exp_pos ξ.re
  nlinarith [pos_of_mul_pos_right h3 h4.le]

theorem norm_xCoord_neg_exp_sq (n : ℕ) {ξ : ℂ} (h : -Complex.exp ξ ≠ 1) :
    ‖xCoord n (-Complex.exp ξ)‖ ^ 2 =
      (n : ℝ) ^ 2 * ((Real.cosh ξ.re - Real.cos ξ.im) / (Real.cosh ξ.re + Real.cos ξ.im)) := by
  rw [xCoord_neg_exp n h, norm_mul, norm_neg, Complex.norm_natCast, mul_pow,
    norm_tanh_half_sq h]

theorem center_exponent_le (n : ℕ) {ρ τ : ℝ} (hρ : |ρ| ≤ τ) :
    ((n / 2 : ℕ) : ℝ) * ρ + n * (-ρ / 2) ≤ τ / 2 := by
  have h1 : ((n / 2 : ℕ) : ℝ) * 2 ≤ n := by exact_mod_cast Nat.div_mul_le_self n 2
  have h2 : (n : ℝ) ≤ ((n / 2 : ℕ) : ℝ) * 2 + 1 := by
    exact_mod_cast (by omega : n ≤ n / 2 * 2 + 1)
  have hρ' := abs_le.mp hρ
  have e : ((n / 2 : ℕ) : ℝ) * ρ + n * (-ρ / 2) = (((n / 2 : ℕ) : ℝ) - n / 2) * ρ := by ring
  rw [e]
  rcases le_total 0 ρ with h | h <;> nlinarith

/-- The transform `S̃_f` on the far part of the contour (`eq:far-sector-expansion`, last
step of the proof): `|S̃_f(z)| ≤ e^{τ/2} ‖B f‖_{x₀} (2cos(α/2))^n e^{nτ²/2}` at
`z = -e^{ρ+iθ}` with `|ρ| ≤ τ` and angle at least `α`, where `x₀ = (4/3) n α`. -/
theorem testGFTilde_bound_far__sol {n : ℕ} (hn : 0 < n) (f : ℂ[X]) {τ α ρ θ : ℝ}
    (hα0 : 0 < α) (hτα : 4 * τ ≤ α) (hα : α ≤ 1 / 16) (hρ : |ρ| ≤ τ) (hθ : α ≤ angDist θ)
    (hz1 : -Complex.exp (ρ + θ * Complex.I) ≠ 1)
    (hdeg : (f.natDegree : ℝ) ≤ n * α ^ 2 / 2) :
    ‖testGFTilde n f (-Complex.exp (ρ + θ * Complex.I))‖ ≤
      Real.exp (τ / 2) * polyDiskNorm (binTransform n f) (4 / 3 * n * α) *
        (2 * Real.cos (α / 2)) ^ n * Real.exp (n * τ ^ 2 / 2) := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hτ : 0 ≤ τ := (abs_nonneg ρ).trans hρ
  set z := -Complex.exp (ρ + θ * Complex.I) with hz
  have hz0 : z ≠ 0 := neg_ne_zero.mpr (Complex.exp_ne_zero _)
  set ξ : ℂ := -(ρ + θ * Complex.I) with hξ
  set ξα : ℂ := -(ρ + α * Complex.I) with hξα
  have hξre : ξ.re = -ρ := by simp [hξ]
  have hξim : ξ.im = -θ := by simp [hξ]
  have hξαre : ξα.re = -ρ := by simp [hξα]
  have hξαim : ξα.im = -α := by simp [hξα]
  have hzinv : z⁻¹ = -Complex.exp ξ := by rw [hz, hξ, Complex.exp_neg, inv_neg]
  have hν1 : -Complex.exp ξ ≠ 1 := by
    rw [← hzinv]; intro h; exact hz1 (inv_eq_one.mp h)
  have hcosα : 0 < Real.cos α := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos],
    by linarith [Real.pi_gt_three]⟩
  have hνα1 : -Complex.exp ξα ≠ 1 := by
    intro h
    have h2 := cosh_add_cos_pos (ξ := ξα)
    have hre := congrArg Complex.re h
    have him := congrArg Complex.im h
    rw [Complex.neg_re, Complex.exp_re, hξαre, hξαim] at hre
    have : Real.cos (-α) > 0 := by rw [Real.cos_neg]; exact hcosα
    have he := Real.exp_pos (-ρ)
    simp only [Complex.one_re] at hre
    nlinarith
  -- the radius `x₀` and the degree
  set x₀ := 4 / 3 * n * α with hx₀def
  have hx₀ : 0 < x₀ := by positivity
  have hx₀n : x₀ ≤ n := by rw [hx₀def]; nlinarith
  have hfn : f.natDegree ≤ n := by
    have : (f.natDegree : ℝ) ≤ n := hdeg.trans (by nlinarith)
    exact_mod_cast this
  have hG : (binTransform n f).natDegree ≤ f.natDegree := (natDegree_binTransform hn hfn).le
  have hD : (f.natDegree : ℝ) ≤ x₀ ^ 2 / (2 * n) := by
    rw [hx₀def, le_div_iff₀ (by positivity)]
    nlinarith
  -- moduli and coordinates
  have hnorm : ‖-Complex.exp ξα‖ = ‖-Complex.exp ξ‖ := by
    rw [norm_neg, norm_neg, Complex.norm_exp, Complex.norm_exp, hξre, hξαre]
  have hcos : Real.cos θ ≤ Real.cos α := by
    rw [cos_eq_cos_angDist θ]
    exact Real.cos_le_cos_of_nonneg_of_le_pi hα0.le (angDist_le_pi θ) hθ
  have hx : ‖xCoord n (-Complex.exp ξα)‖ ≤ ‖xCoord n (-Complex.exp ξ)‖ := by
    refine (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp ?_
    rw [norm_xCoord_neg_exp_sq n hνα1, norm_xCoord_neg_exp_sq n hν1]
    have h1 := cosh_add_cos_pos hνα1
    have h2 := cosh_add_cos_pos hν1
    rw [hξre, hξim] at h2
    rw [hξαre, hξαim] at h1
    rw [hξre, hξim, hξαre, hξαim, Real.cos_neg, Real.cos_neg]
    rw [Real.cos_neg] at h1 h2
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [div_le_div_iff₀ h1 h2]
    have hc := Real.one_le_cosh (-ρ)
    nlinarith
  have hx₀' : ‖xCoord n (-Complex.exp ξα)‖ ≤ x₀ := by
    rw [xCoord_neg_exp n hνα1, norm_mul, norm_neg, Complex.norm_natCast]
    have hw : ‖ξα / 2‖ ≤ 5 / 8 * α := by
      rw [norm_div, Complex.norm_two]
      have := Complex.norm_le_abs_re_add_abs_im ξα
      rw [hξαre, hξαim, abs_neg, abs_neg, abs_of_pos hα0] at this
      linarith
    have ht := norm_tanh_le (w := ξα / 2) (hw.trans (by nlinarith))
    have hw0 := norm_nonneg (ξα / 2)
    have : ‖Complex.tanh (ξα / 2)‖ ≤ 4 / 3 * α := by
      refine ht.trans ?_
      have h2 : ‖ξα / 2‖ ^ 2 ≤ 1 / 64 := by nlinarith
      nlinarith
    rw [hx₀def]
    nlinarith
  have hcmp := monotone_weight_compare hn (binTransform n f) hG hx₀ hx₀n hD
    (fun x hx ↦ norm_eval_le_polyDiskNorm _ hx) hν1 hνα1 hnorm hx hx₀'
  -- assemble
  rw [testGFTilde_eq f hz0, hzinv, testGF_eval hn f hν1, norm_mul, norm_zpow]
  have hzn : ‖z‖ = Real.exp ρ := by rw [hz, norm_neg, Complex.norm_exp]; simp
  rw [hzn]
  rw [norm_one_add_exp ξα, hξαre] at hcmp
  set Γ := polyDiskNorm (binTransform n f) x₀ with hΓ
  have hΓ0 : 0 ≤ Γ := (norm_nonneg _).trans
    (norm_eval_le_polyDiskNorm (binTransform n f) (x := 0) (by simpa using hx₀.le))
  have hws : weightS ξα ^ n ≤ (2 * Real.cos (α / 2)) ^ n * Real.exp (n * τ ^ 2 / 2) := by
    have hξαeq : ξα = ⟨-ρ, -α⟩ := Complex.ext hξαre hξαim
    rw [hξαeq]
    exact weightS_pow_le_of_far n (by rwa [abs_neg]) (by linarith) hα0.le
      (by linarith [Real.pi_gt_three]) (by rw [abs_neg, abs_of_pos hα0])
      (by rw [abs_neg, abs_of_pos hα0]; linarith [Real.pi_gt_three])
  have hexp : Real.exp ρ ^ ((n / 2 : ℕ) : ℤ) * (Real.exp (-ρ / 2) * weightS ξα) ^ n ≤
      Real.exp (τ / 2) * weightS ξα ^ n := by
    rw [zpow_natCast, mul_pow, ← mul_assoc, ← Real.exp_nat_mul, ← Real.exp_nat_mul,
      ← Real.exp_add]
    apply mul_le_mul_of_nonneg_right _ (by unfold weightS; positivity)
    exact Real.exp_le_exp.mpr (center_exponent_le n hρ)
  calc Real.exp ρ ^ ((n / 2 : ℕ) : ℤ) *
        ‖(1 - -Complex.exp ξ) ^ n * (binTransform n f).eval (xCoord n (-Complex.exp ξ))‖
      ≤ Real.exp ρ ^ ((n / 2 : ℕ) : ℤ) * (Γ * (Real.exp (-ρ / 2) * weightS ξα) ^ n) := by
        exact mul_le_mul_of_nonneg_left hcmp (by positivity)
    _ = Γ * (Real.exp ρ ^ ((n / 2 : ℕ) : ℤ) * (Real.exp (-ρ / 2) * weightS ξα) ^ n) := by ring
    _ ≤ Γ * (Real.exp (τ / 2) * ((2 * Real.cos (α / 2)) ^ n * Real.exp (n * τ ^ 2 / 2))) := by
        refine mul_le_mul_of_nonneg_left (hexp.trans ?_) hΓ0
        exact mul_le_mul_of_nonneg_left hws (Real.exp_pos _).le
    _ = _ := by ring

variable {Λs : ℝ} {n : ℕ} {S : Standing Λs n} {C : CentralData S} {W : WorkingBlock C}
  {η : ℝ}

end SymBoolFunc

end

theorem solution : type_of% @SymBoolFunc.testGFTilde_bound_far__sol := @SymBoolFunc.testGFTilde_bound_far__sol
