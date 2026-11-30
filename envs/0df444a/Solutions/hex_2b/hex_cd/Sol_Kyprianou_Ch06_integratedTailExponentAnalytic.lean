-- Prove2me | solution 1 for Kyprianou.Ch06.integratedTailExponentAnalytic
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T18:17:28.478135+00:00
-- url     : https://prove2.me/submissions/549fc95e-3dc6-49d8-a59b-219b35b401ae

import Theorems.hex_3e.hex_34.Thm_Kyprianou_Ch02_subordinatorExponentComplexLaplaceAnalyticV1
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
set_option autoImplicit false

/-- The exponentially transformed integrated-tail exponent is analytic up to the right half-plane boundary. -/
theorem solution (g : ℝ → ℝ) (hg : Measurable g)
    (hpos : ∀ t, 0 < t → 0 ≤ g t)
    (hi : IntegrableOn (fun t => (1-Real.exp (-t))*g t) (Ioi 0))
    (k d c : ℝ) (hd : 0 ≤ d) (hc : 0 ≤ c) (s : NNReal) :
    let E : ℂ → ℂ := fun z => (k:ℂ) + (d:ℂ)*z +
      ∫ t in Ioi (0:ℝ), (1-Complex.exp (-z*(t:ℂ)))*(↑(c*g t):ℂ)
    DiffContOnCl ℂ (fun z => Complex.exp (-((s:ℝ):ℂ)*E z))
      {z : ℂ | 0 < z.re} := by
  dsimp only
  let f : ℝ → ENNReal := fun t => ENNReal.ofReal (c*g t)
  let m : Measure ℝ := volume.withDensity f
  have hf : Measurable f := (measurable_const.mul hg).ennreal_ofReal
  have hft (Q : Measure ℝ) : ∀ᵐ t ∂Q, f t < ⊤ :=
    Eventually.of_forall fun t => ENNReal.ofReal_lt_top
  have hi' : Integrable (fun t : ℝ => 2*c*((1-Real.exp (-t))*g t))
      (volume.restrict (Ioi 0)) := hi.const_mul _
  have hint : Integrable (fun t : ℝ => min 1 |t|) (m.restrict (Ioi 0)) := by
    rw [show m.restrict (Ioi 0) = (volume.restrict (Ioi 0)).withDensity f from
      restrict_withDensity measurableSet_Ioi f]
    apply (integrable_withDensity_iff_integrable_smul' hf
      (hft (volume.restrict (Ioi 0)))).mpr
    refine hi'.mono' (hf.ennreal_toReal.aestronglyMeasurable.smul
      (by fun_prop)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht' : 0 < t := ht
    have hcg : 0 ≤ c*g t := mul_nonneg hc (hpos t ht')
    have hmin : min 1 t ≤ 2*(1-Real.exp (-t)) := by
      have hex := Real.add_one_le_exp t
      have he : Real.exp (-t) ≤ 1/(1+t) := by
        rw [Real.exp_neg,← one_div]
        apply one_div_le_one_div_of_le (by positivity)
        linarith
      by_cases ht1 : t ≤ 1
      · rw [min_eq_right ht1]
        have h : t ≤ 2*(1-1/(1+t)) := by
          have hz : t*(1+t) ≤ 2*t := by nlinarith [mul_nonneg ht'.le (sub_nonneg.mpr ht1)]
          calc
            t ≤ 2*t/(1+t) := (le_div_iff₀ (by positivity)).2 hz
            _ = 2*(1-1/(1+t)) := by field_simp <;> ring
        linarith
      · rw [min_eq_left (le_of_not_ge ht1)]
        have h : 1/(1+t) ≤ 1/2 := one_div_le_one_div_of_le (by norm_num) (by linarith)
        linarith
    rw [smul_eq_mul,Real.norm_eq_abs,abs_of_pos ht',
      ENNReal.toReal_ofReal hcg,abs_of_nonneg (mul_nonneg hcg (le_min zero_le_one ht'.le))]
    nlinarith [mul_le_mul_of_nonneg_left hmin hcg]
  have he (z : ℂ) :
      (∫ t in Ioi (0:ℝ), (1-Complex.exp (-z*(t:ℂ))) ∂m) =
      ∫ t in Ioi (0:ℝ), (1-Complex.exp (-z*(t:ℂ)))*(↑(c*g t):ℂ) := by
    rw [show m.restrict (Ioi 0) = (volume.restrict (Ioi 0)).withDensity f from
      restrict_withDensity measurableSet_Ioi f]
    rw [integral_withDensity_eq_integral_toReal_smul hf (hft _) ]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht' : 0 < t := ht
    rw [show (f t).toReal = c*g t from ENNReal.toReal_ofReal (mul_nonneg hc (hpos t ht'))]
    rw [Complex.real_smul]
    ring
  have hbase := (Kyprianou.Ch02.subordinatorExponentComplexLaplaceAnalyticV1
    m hint d hd s).1
  have hmul : DiffContOnCl ℂ (fun z => Complex.exp (-((s:ℝ):ℂ)*(k:ℂ)) *
      Complex.exp (-((s:ℝ):ℂ)*((d:ℂ)*z +
        ∫ t in Ioi (0:ℝ), (1-Complex.exp (-z*(t:ℂ))) ∂m)))
      {z : ℂ | 0 < z.re} := by
    constructor
    · exact hbase.differentiableOn.const_mul _
    · exact continuousOn_const.mul hbase.continuousOn
  convert hmul using 1
  funext z
  rw [he z,← Complex.exp_add]
  congr 1
  ring
