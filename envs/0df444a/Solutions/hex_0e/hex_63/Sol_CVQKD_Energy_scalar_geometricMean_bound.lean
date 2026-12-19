-- Prove2me | solution 1 for CVQKD.Energy.scalar_geometricMean_bound
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:16:07.986573+00:00
-- url     : https://prove2.me/submissions/0f22f0bc-37c1-4553-9e39-c2aecf7b48a9

import Definitions.hex_c9.hex_4d.Def_CVQKD_TraceClass_TraceNormSandwichContinuity
import Mathlib.MeasureTheory.Integral.Bochner.Basic

noncomputable section

/-! A Hermitian cross-term estimate from positive real polarization. It uses
the established positive-decomposition trace norm, with no non-Hermitian norm
or purification assumption. The scalar optimization includes zero masses. -/
set_option backward.isDefEq.respectTransparency false
open scoped ComplexOrder
open MeasureTheory
open CVQKD
open CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.Operator ContinuousLinearMap
variable {H G : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]

theorem solution {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : ∀ t : ℝ, 0 < t → c ≤ t * a + t⁻¹ * b) :
    c ≤ 2 * Real.sqrt (a * b) := by
  by_cases ha0 : a = 0
  · have hc : c ≤ 0 := by
      apply le_of_forall_pos_le_add
      intro ε hε
      have hb1 : 0 < b + 1 := by linarith
      have hh := h ((b + 1) / ε) (div_pos hb1 hε)
      simp only [ha0, mul_zero, zero_add, inv_div] at hh
      have he : ε / (b + 1) * b ≤ ε := by
        rw [div_mul_eq_mul_div, div_le_iff₀ hb1]
        nlinarith
      simpa only [zero_add] using hh.trans he
    simpa only [ha0, zero_mul, Real.sqrt_zero, mul_zero] using hc
  by_cases hb0 : b = 0
  · have hc : c ≤ 0 := by
      apply le_of_forall_pos_le_add
      intro ε hε
      have ha1 : 0 < a + 1 := by linarith
      have hh := h (ε / (a + 1)) (div_pos hε ha1)
      simp only [hb0, mul_zero, add_zero] at hh
      have he : ε / (a + 1) * a ≤ ε := by
        rw [div_mul_eq_mul_div, div_le_iff₀ ha1]
        nlinarith
      simpa only [zero_add] using hh.trans he
    simpa only [hb0, mul_zero, Real.sqrt_zero] using hc
  have hap : 0 < Real.sqrt a := Real.sqrt_pos.mpr (lt_of_le_of_ne ha (Ne.symm ha0))
  have hbp : 0 < Real.sqrt b := Real.sqrt_pos.mpr (lt_of_le_of_ne hb (Ne.symm hb0))
  have hh := h (Real.sqrt b / Real.sqrt a) (div_pos hbp hap)
  have he : Real.sqrt b / Real.sqrt a * a +
      (Real.sqrt b / Real.sqrt a)⁻¹ * b = 2 * Real.sqrt (a * b) := by
    rw [Real.sqrt_mul ha, inv_div]
    have has := Real.sq_sqrt ha
    have hbs := Real.sq_sqrt hb
    field_simp
    nlinarith
  exact hh.trans_eq he
