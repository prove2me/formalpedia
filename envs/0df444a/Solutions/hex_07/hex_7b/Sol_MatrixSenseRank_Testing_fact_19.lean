-- Prove2me | solution 1 for MatrixSenseRank.Testing.fact_19
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T00:13:55.230302+00:00
-- url     : https://prove2.me/submissions/2034938b-7f09-46ec-a1f2-4b3725e6cf2c

import Mathlib
import Definitions.hex_06.hex_1d.Def_MatrixSenseRank_Testing_Moments

section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace MSR.Dev.F19

theorem ofReal_mul_cpow {a : ℝ} (ha : 0 < a) {z : ℂ} (hz : z ≠ 0) (r : ℂ) :
    ((a : ℂ) * z) ^ r = (a : ℂ) ^ r * z ^ r := by
  have ha' : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
  rw [Complex.cpow_def_of_ne_zero (mul_ne_zero ha' hz), Complex.log_ofReal_mul ha hz,
    add_mul, Complex.exp_add, Complex.ofReal_log ha.le, ← Complex.cpow_def_of_ne_zero ha', ← Complex.cpow_def_of_ne_zero hz]

theorem L1 (w : ℂ) (hw : w.re < 1 / 2) :
    Integrable (fun x : ℝ => Complex.exp (w * (x : ℂ) ^ 2)) (gaussianReal 0 1) ∧
    ∫ x, Complex.exp (w * (x : ℂ) ^ 2) ∂(gaussianReal 0 1) = (1 - 2 * w) ^ (-(1 / 2 : ℂ)) := by
  have hb : 0 < ((1 / 2 : ℂ) - w).re := by simp; linarith
  have hfun : ∀ x : ℝ, gaussianPDFReal 0 1 x • Complex.exp (w * (x : ℂ) ^ 2) =
      (((Real.sqrt (2 * Real.pi))⁻¹ : ℝ) : ℂ) * Complex.exp (-((1 / 2 : ℂ) - w) * (x : ℂ) ^ 2) := by
    intro x
    rw [gaussianPDFReal_def, Complex.real_smul]
    simp only [NNReal.coe_one, mul_one, sub_zero]
    push_cast
    rw [mul_assoc]
    congr 1
    rw [← Complex.exp_add]
    congr 1
    ring
  have hint : Integrable (fun x : ℝ => gaussianPDFReal 0 1 x • Complex.exp (w * (x : ℂ) ^ 2)) := by
    simp_rw [hfun]
    exact (integrable_cexp_neg_mul_sq hb).const_mul _
  refine ⟨?_, ?_⟩
  · rw [gaussianReal_of_var_ne_zero _ one_ne_zero]
    rw [integrable_withDensity_iff_integrable_smul' (measurable_gaussianPDF 0 1)
      (ae_of_all _ fun _ => gaussianPDF_lt_top)]
    simpa [toReal_gaussianPDF] using hint
  · rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
    simp_rw [hfun]
    rw [integral_const_mul, integral_gaussian_complex hb]
    have hb0 : ((1 / 2 : ℂ) - w) ≠ 0 := fun h => by rw [h] at hb; simp at hb
    have e1 : (1 - 2 * w) = ((2 : ℝ) : ℂ) * ((1 / 2 : ℂ) - w) := by push_cast; ring
    have e2 : (Real.pi : ℂ) / ((1 / 2 : ℂ) - w) = (Real.pi : ℂ) * ((1 / 2 : ℂ) - w)⁻¹ := by
      rw [div_eq_mul_inv]
    have harg : ((1 / 2 : ℂ) - w).arg ≠ Real.pi := by
      intro h
      have := Complex.arg_le_pi_div_two_iff.mpr (Or.inl hb.le)
      linarith [Real.pi_pos]
    have e3 : (((1 / 2 : ℂ) - w)⁻¹) ^ (1 / 2 : ℂ) = (((1 / 2 : ℂ) - w) ^ (-(1 / 2 : ℂ))) := by
      rw [Complex.inv_cpow _ _ harg, Complex.cpow_neg]
    have e4 : (((Real.sqrt (2 * Real.pi))⁻¹ : ℝ) : ℂ) * (Real.pi : ℂ) ^ (1 / 2 : ℂ)
        = ((2 : ℝ) : ℂ) ^ (-(1 / 2 : ℂ)) := by
      have h1 : (Real.pi : ℂ) ^ (1 / 2 : ℂ) = ((Real.sqrt Real.pi : ℝ) : ℂ) := by
        rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow Real.pi_pos.le]; push_cast; rfl
      have h2 : ((2 : ℝ) : ℂ) ^ (-(1 / 2 : ℂ)) = (((2 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) := by
        rw [Complex.ofReal_cpow (by norm_num)]; push_cast; rfl
      rw [h1, h2, ← Complex.ofReal_mul]
      congr 1
      rw [Real.sqrt_mul (by norm_num), Real.rpow_neg (by norm_num), ← Real.sqrt_eq_rpow, mul_inv,
        mul_comm]
      have : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
      field_simp
    rw [e1, e2, ofReal_mul_cpow (by norm_num) hb0, ofReal_mul_cpow Real.pi_pos (inv_ne_zero hb0), e3,
      ← e4]
    ring

theorem L2 (c : ℂ) :
    Integrable (fun y : ℝ => Complex.exp (c * (y : ℂ))) (gaussianReal 0 1) ∧
    ∫ y, Complex.exp (c * (y : ℂ)) ∂(gaussianReal 0 1) = Complex.exp (c ^ 2 / 2) := by
  refine ⟨?_, ?_⟩
  · refine (integrable_exp_mul_gaussianReal (μ := 0) (v := 1) c.re).mono' ?_ ?_
    · exact (by fun_prop : Continuous fun y : ℝ => Complex.exp (c * (y : ℂ))).aestronglyMeasurable
    · refine ae_of_all _ (fun y => ?_)
      rw [Complex.norm_exp]; simp
  · have := complexMGF_id_gaussianReal (μ := 0) (v := 1) c
    simpa [complexMGF] using this

theorem part1 (s : ℂ) (hs : |s.re| < 1) :
    Integrable (fun p : ℝ × ℝ => Complex.exp (s * ((p.1 : ℂ) * (p.2 : ℂ))))
      ((gaussianReal 0 1).prod (gaussianReal 0 1)) ∧
    ∫ p : ℝ × ℝ, Complex.exp (s * ((p.1 : ℂ) * (p.2 : ℂ)))
      ∂((gaussianReal 0 1).prod (gaussianReal 0 1)) = (1 - s ^ 2) ^ (-(1 / 2 : ℂ)) := by
  have hre : (s ^ 2 / 2).re < 1 / 2 := by
    have h1 : s.re ^ 2 < 1 := by
      have := sq_abs s.re
      nlinarith [abs_nonneg s.re]
    simp [sq]
    nlinarith [sq_nonneg s.im]
  have hmeas : Continuous fun p : ℝ × ℝ => Complex.exp (s * ((p.1 : ℂ) * (p.2 : ℂ))) := by fun_prop
  have hinner : ∀ x : ℝ, ∫ y, Complex.exp (s * ((x : ℂ) * (y : ℂ))) ∂(gaussianReal 0 1)
      = Complex.exp ((s ^ 2 / 2) * (x : ℂ) ^ 2) := by
    intro x
    have := (L2 (s * x)).2
    simp_rw [← mul_assoc]
    rw [this]; congr 1; ring
  have hint : Integrable (fun p : ℝ × ℝ => Complex.exp (s * ((p.1 : ℂ) * (p.2 : ℂ))))
      ((gaussianReal 0 1).prod (gaussianReal 0 1)) := by
    rw [integrable_prod_iff hmeas.aestronglyMeasurable]
    refine ⟨ae_of_all _ (fun x => ?_), ?_⟩
    · simp_rw [← mul_assoc]
      exact (L2 (s * x)).1
    · have hnorm : ∀ x : ℝ, ∫ y, ‖Complex.exp (s * ((x : ℂ) * (y : ℂ)))‖ ∂(gaussianReal 0 1)
          = Real.exp (s.re ^ 2 / 2 * x ^ 2) := by
        intro x
        have h1 : ∀ y : ℝ, ‖Complex.exp (s * ((x : ℂ) * (y : ℂ)))‖ = Real.exp ((s.re * x) * y) := by
          intro y; rw [Complex.norm_exp]; congr 1; simp [mul_assoc]
        simp_rw [h1]
        have := congrFun (mgf_id_gaussianReal (μ := 0) (v := 1)) (s.re * x)
        simp only [mgf, id] at this
        rw [this]
        simp; ring_nf
      simp_rw [hnorm]
      have hr2 : (((s.re ^ 2 / 2 : ℝ) : ℂ)).re < 1 / 2 := by
        rw [Complex.ofReal_re]; nlinarith [sq_abs s.re, abs_nonneg s.re]
      have hL := (L1 _ hr2).1.norm
      refine hL.congr (ae_of_all _ (fun x => ?_))
      have : (((s.re ^ 2 / 2 : ℝ) : ℂ) * (x : ℂ) ^ 2) = ((s.re ^ 2 / 2 * x ^ 2 : ℝ) : ℂ) := by
        push_cast; ring
      simp only [this, Complex.norm_exp, Complex.ofReal_re]
  refine ⟨hint, ?_⟩
  rw [integral_prod _ hint]
  simp_rw [hinner]
  rw [(L1 _ hre).2]
  congr 2
  ring

end MSR.Dev.F19
end

section
set_option autoImplicit false
open MeasureTheory

namespace MSR.Dev.F19

theorem csqrt_ofReal {x : ℝ} (hx : 0 ≤ x) : Complex.sqrt (x : ℂ) = ((Real.sqrt x : ℝ) : ℂ) := by
  unfold Complex.sqrt
  rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow hx]
  push_cast; norm_num

theorem part1' (s : ℂ) (hs : |s.re| < 1) :
    Integrable (fun z : ℝ => Complex.exp (s * (z : ℂ))) MatrixSenseRank.Testing.productNormal ∧
    (∫ z : ℝ, Complex.exp (s * (z : ℂ)) ∂MatrixSenseRank.Testing.productNormal) =
      (Complex.sqrt (1 - s ^ 2))⁻¹ := by
  have hf : Measurable (fun p : ℝ × ℝ => p.1 * p.2) := by fun_prop
  have hg : Continuous (fun z : ℝ => Complex.exp (s * (z : ℂ))) := by fun_prop
  have hp := part1 s hs
  unfold MatrixSenseRank.Testing.productNormal
  refine ⟨?_, ?_⟩
  · rw [integrable_map_measure hg.aestronglyMeasurable hf.aemeasurable]
    simpa [Function.comp_def] using hp.1
  · rw [integral_map hf.aemeasurable hg.aestronglyMeasurable]
    simp only [Complex.ofReal_mul]
    rw [hp.2]
    unfold Complex.sqrt
    rw [Complex.cpow_neg]
    norm_num

end MSR.Dev.F19

namespace MatrixSenseRank.Testing
open MSR.Dev.F19

theorem chk_fact_19 :
    (∀ s : ℂ, |s.re| < 1 →
      Integrable (fun z : ℝ => Complex.exp (s * (z : ℂ))) productNormal ∧
      (∫ z : ℝ, Complex.exp (s * (z : ℂ)) ∂productNormal) =
        (Complex.sqrt (1 - s ^ 2))⁻¹) ∧
    (∀ t : ℝ,
      Integrable (fun z : ℝ => Complex.exp (Complex.I * (t : ℂ) * (z : ℂ))) productNormal ∧
      (∫ z : ℝ, Complex.exp (Complex.I * (t : ℂ) * (z : ℂ)) ∂productNormal) =
        ((Real.sqrt (1 + t ^ 2))⁻¹ : ℝ)) ∧
    (∀ t : ℝ, |t| < 1 →
      Integrable (fun z : ℝ => Real.exp (t * z)) productNormal ∧
      mgfValue productNormal t = (Real.sqrt (1 - t ^ 2))⁻¹) := by
  refine ⟨part1', fun t => ?_, fun t ht => ?_⟩
  · have h := part1' (Complex.I * (t : ℂ)) (by simp)
    refine ⟨h.1, ?_⟩
    rw [h.2]
    have : (1 : ℂ) - (Complex.I * (t : ℂ)) ^ 2 = ((1 + t ^ 2 : ℝ) : ℂ) := by
      push_cast; ring_nf; simp
    rw [this, csqrt_ofReal (by positivity)]
    push_cast; rfl
  · have h := part1' (t : ℂ) (by simpa using ht)
    have hI : Integrable (fun z : ℝ => Real.exp (t * z)) productNormal := by
      refine h.1.norm.congr (ae_of_all _ (fun z => ?_))
      simp [Complex.norm_exp]
    refine ⟨hI, ?_⟩
    have hc : ((mgfValue productNormal t : ℝ) : ℂ) = ((((Real.sqrt (1 - t ^ 2))⁻¹ : ℝ)) : ℂ) := by
      have e1 : ((mgfValue productNormal t : ℝ) : ℂ) =
          ∫ z : ℝ, Complex.exp ((t : ℂ) * (z : ℂ)) ∂productNormal := by
        unfold mgfValue ProbabilityTheory.mgf
        simp only [id]
        rw [← integral_complex_ofReal (f := fun x : ℝ => Real.exp (t * x))]
        refine integral_congr_ae (ae_of_all _ (fun z => ?_))
        simp [Complex.ofReal_exp]
      rw [e1, h.2]
      have : (1 : ℂ) - (t : ℂ) ^ 2 = ((1 - t ^ 2 : ℝ) : ℂ) := by push_cast; ring
      rw [this, csqrt_ofReal (by nlinarith [abs_lt.mp ht, sq_abs t, abs_nonneg t])]
      push_cast; rfl
    exact_mod_cast hc

end MatrixSenseRank.Testing
end

theorem solution : type_of% @MatrixSenseRank.Testing.chk_fact_19 := @MatrixSenseRank.Testing.chk_fact_19
