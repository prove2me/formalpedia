-- Prove2me | solution 1 for IncoherentPurity.Adaptive.chi_square_lower_tail
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T15:56:24.016384+00:00
-- url     : https://prove2.me/submissions/8758dea1-3fd8-439f-8f28-c16724eada17

import Definitions.hex_6d.hex_5c.Def_IncoherentPurity_Adaptive_Estimators
import Definitions.hex_f8.hex_f9.Def_IncoherentPurity_Adaptive_Analytic

open MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal ComplexOrder Matrix.Norms.Frobenius
set_option autoImplicit false
noncomputable section
open IncoherentPurity.Adaptive

/-- Gaussian MGF of `-x²` at `λ = 1/(2v)`: `E exp(-x²/(2v)) = 1/√2` for `x ~ N(0,v)`. -/
theorem aux_chi_mgf (v : ℝ) (hv : 0 < v) :
    ∫ x, Real.exp (-(1 / (2 * v)) * x ^ 2) ∂(gaussianReal 0 (Real.toNNReal v)) =
      1 / Real.sqrt 2 := by
  have hv' : Real.toNNReal v ≠ 0 := by
    intro h; rw [Real.toNNReal_eq_zero] at h; linarith
  rw [integral_gaussianReal_eq_integral_smul hv']
  have hc : ((Real.toNNReal v : NNReal) : ℝ) = v := Real.coe_toNNReal v hv.le
  have e : ∀ x : ℝ, gaussianPDFReal 0 (Real.toNNReal v) x • Real.exp (-(1 / (2 * v)) * x ^ 2) =
      (Real.sqrt (2 * Real.pi * v))⁻¹ * Real.exp (-(1 / v) * x ^ 2) := by
    intro x
    rw [gaussianPDFReal, hc, smul_eq_mul, mul_assoc, ← Real.exp_add]
    congr 2
    field_simp; ring
  simp_rw [e]
  rw [integral_const_mul, integral_gaussian]
  have h1 : Real.pi / (1 / v) = Real.pi * v := by field_simp
  rw [h1, show 2 * Real.pi * v = 2 * (Real.pi * v) by ring, Real.sqrt_mul (by norm_num)]
  have h2 : 0 < Real.sqrt (Real.pi * v) := Real.sqrt_pos.mpr (by positivity)
  have h3 : 0 < Real.sqrt 2 := by positivity
  field_simp

theorem solution (m : ℕ) (v : ℝ) (hv : 0 < v) :
  gaussianPrior m v {θ | normSq θ ≤ (m : ℝ) * v / 2} ≤ ENNReal.ofReal (Real.exp (-(m : ℝ) / 16)) := by
  set lam : ℝ := 1 / (2 * v) with hlam
  have hlam0 : 0 < lam := by positivity
  set f : Vec m → ℝ := fun θ => ∏ i, Real.exp (-lam * θ i ^ 2) with hf
  have hfeq : ∀ θ : Vec m, f θ = Real.exp (-lam * normSq θ) := by
    intro θ
    simp only [hf, normSq, dot, ← Real.exp_sum, Finset.mul_sum, pow_two]
  have hfmeas : Measurable f := by
    simp only [hf]
    exact Finset.measurable_prod _ (fun i _ =>
      Real.measurable_exp.comp (measurable_const.mul ((measurable_pi_apply i).pow_const 2)))
  have hf0 : ∀ θ, 0 ≤ f θ := fun θ => Finset.prod_nonneg (fun _ _ => (Real.exp_pos _).le)
  have hf1 : ∀ θ, f θ ≤ 1 := by
    intro θ
    rw [hfeq, Real.exp_le_one_iff]
    have : 0 ≤ normSq θ := by
      unfold normSq dot; exact Finset.sum_nonneg (fun i _ => mul_self_nonneg _)
    nlinarith
  have hP : IsProbabilityMeasure (gaussianPrior m v) := by
    unfold gaussianPrior; infer_instance
  have hint : Integrable f (gaussianPrior m v) := by
    refine Integrable.of_bound hfmeas.aestronglyMeasurable 1 (ae_of_all _ (fun θ => ?_))
    rw [Real.norm_eq_abs, abs_of_nonneg (hf0 θ)]; exact hf1 θ
  have hI : ∫ θ, f θ ∂(gaussianPrior m v) = (1 / Real.sqrt 2) ^ m := by
    unfold gaussianPrior
    simp only [hf]
    rw [integral_fintype_prod_eq_prod (fun _ x => Real.exp (-lam * x ^ 2))]
    simp only [hlam, aux_chi_mgf v hv, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hL : ∫⁻ θ, ENNReal.ofReal (f θ) ∂(gaussianPrior m v) =
      ENNReal.ofReal ((1 / Real.sqrt 2) ^ m) := by
    rw [← hI, ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ hf0)]
  set a : ℝ := Real.exp (-(m : ℝ) / 4) with ha
  have ha0 : 0 < a := Real.exp_pos _
  have hsub : {θ : Vec m | normSq θ ≤ (m : ℝ) * v / 2} ⊆
      {θ | ENNReal.ofReal a ≤ ENNReal.ofReal (f θ)} := by
    intro θ hθ
    simp only [Set.mem_ofPred_eq] at hθ ⊢
    apply ENNReal.ofReal_le_ofReal
    rw [hfeq, ha, Real.exp_le_exp]
    have : lam * normSq θ ≤ lam * ((m : ℝ) * v / 2) := mul_le_mul_of_nonneg_left hθ hlam0.le
    have e : lam * ((m : ℝ) * v / 2) = (m : ℝ) / 4 := by rw [hlam]; field_simp; ring
    linarith
  have hmk := mul_meas_ge_le_lintegral₀ (μ := gaussianPrior m v)
    hfmeas.ennreal_ofReal.aemeasurable (ENNReal.ofReal a)
  rw [hL] at hmk
  have hmono := (mul_le_mul_right (measure_mono hsub) (ENNReal.ofReal a)).trans hmk
  have hne : ENNReal.ofReal a ≠ 0 := by simpa using ha0
  rw [mul_comm, ← ENNReal.le_div_iff_mul_le (Or.inl hne) (Or.inl ENNReal.ofReal_ne_top),
    ← ENNReal.ofReal_div_of_pos ha0] at hmono
  refine hmono.trans (ENNReal.ofReal_le_ofReal ?_)
  -- (1/√2)^m / e^{-m/4} ≤ e^{-m/16}
  have hs : 1 / Real.sqrt 2 = Real.exp (-(Real.log 2 / 2)) := by
    rw [Real.exp_neg, Real.sqrt_eq_rpow, Real.rpow_def_of_pos (by norm_num), one_div]
    ring_nf
  rw [hs, ← Real.exp_nat_mul, ha, ← Real.exp_sub, Real.exp_le_exp]
  have hl := Real.log_two_gt_d9
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  nlinarith
