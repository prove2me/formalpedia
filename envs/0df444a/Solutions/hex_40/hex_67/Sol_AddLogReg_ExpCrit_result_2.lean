-- Prove2me | solution 1 for AddLogReg.ExpCrit.result_2
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-03T11:12:38.875151+00:00
-- url     : https://prove2.me/submissions/d58cda4b-1287-452d-a028-846261f1e0b9

import Theorems.hex_aa.hex_f6.Thm_AddLogReg_ExpCrit_lemma_1
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open MeasureTheory ProbabilityTheory AddLogReg.ExpCrit

theorem solution {X : Type*} [MeasurableSpace X] (ν : Measure (X × Bool))
    [IsProbabilityMeasure ν]
    (hη : ∀ᵐ x ∂ν.fst, 0 < condProb ν true x ∧ condProb ν true x < 1)
    (F : X → ℝ) (hF : Measurable F) :
    (∀ f : X → ℝ, Measurable f → J ν (F + realStep ν F) ≤ J ν (F + f)) ∧
    (∀ᵐ x ∂ν.fst, F x + realStep ν F x = halfLogit ν x) := by
  have heq : ∀ᵐ x ∂ν.fst, F x + realStep ν F x = halfLogit ν x := by
    filter_upwards [hη] with x hx
    let μ := ν.condKernel x
    let p := condProb ν true x
    let q := condProb ν false x
    let t := F x
    have hsum : p + q = 1 := by
      have h := integral_fintype (μ := μ) (f := fun _ => (1 : ℝ)) Integrable.of_finite
      simp only [integral_const, probReal_univ, one_smul, Fintype.sum_bool, smul_eq_mul, mul_one] at h
      exact h.symm
    have hp : 0 < p := hx.1
    have hq : 0 < q := by linarith [show p < 1 from hx.2]
    let D := p * Real.exp (-t) + q * Real.exp t
    have hn : 0 < D := add_pos (mul_pos hp (Real.exp_pos _)) (mul_pos hq (Real.exp_pos _))
    unfold realStep halfLogit wCondExp
    simp only [integral_fintype Integrable.of_finite, Fintype.sum_bool, sgn, one_mul, neg_one_mul, neg_neg, if_true, if_false, Bool.false_eq_true, Bool.true_eq_false, mul_zero, mul_one, smul_eq_mul, zero_add, add_zero]
    change t + 1 / 2 * Real.log ((p * Real.exp (-t) / D) / (q * Real.exp t / D)) = 1 / 2 * Real.log (p / q)
    rw [div_div_div_cancel_right₀ hn.ne', Real.log_div (mul_pos hp (Real.exp_pos _)).ne' (mul_pos hq (Real.exp_pos _)).ne', Real.log_mul hp.ne' (Real.exp_pos _).ne', Real.log_mul hq.ne' (Real.exp_pos _).ne', Real.log_div hp.ne' hq.ne', Real.log_exp, Real.log_exp]
    ring
  refine ⟨?_, heq⟩
  intro f hf
  have hpair : ∀ᵐ z ∂ν, F z.1 + realStep ν F z.1 = halfLogit ν z.1 :=
    ae_of_ae_map (f := Prod.fst) measurable_fst.aemeasurable heq
  have hJ : J ν (F + realStep ν F) = J ν (halfLogit ν) := by
    apply lintegral_congr_ae
    filter_upwards [hpair] with z hz
    simp only [Pi.add_apply, hz]
  rw [hJ]
  exact (lemma_1 ν hη).2.1 (F + f) (hF.add hf)
