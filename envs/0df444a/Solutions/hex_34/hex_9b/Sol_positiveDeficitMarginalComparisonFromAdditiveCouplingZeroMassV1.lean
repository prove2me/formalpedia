-- Prove2me | solution 1 for positiveDeficitMarginalComparisonFromAdditiveCouplingZeroMassV1
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-04T16:57:41.768259+00:00
-- url     : https://prove2.me/submissions/77803a42-5261-430c-9f76-607aadf1f2d5

import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Probability.Distributions.Poisson.Basic
import Mathlib.Tactic.Linarith

open Set MeasureTheory Filter ProbabilityTheory Kyprianou.Ch06
open scoped NNReal ENNReal

theorem solution
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X Y C : Ω → ℝ) (hX : AEMeasurable X P) (hY : AEMeasurable Y P) (hC : Measurable C)
    (hAdd : ∀ᵐ w ∂P, X w = Y w + C w)
    (r b : ℝ) (hb : 0 ≤ b)
    (h0 : ENNReal.ofReal (Real.exp (-r)) ≤ P {w | C w = 0}) :
    |(∫ x, if 0 < x then 1 - Real.exp (-(b*x)) else 0 ∂(P.map X)) -
      (∫ x, if 0 < x then 1 - Real.exp (-(b*x)) else 0 ∂(P.map Y))| ≤ r := by
  set g : ℝ → ℝ := fun x => if 0 < x then 1 - Real.exp (-(b*x)) else 0 with hgdef
  have hgm : Measurable g :=
    Measurable.ite (measurableSet_lt measurable_const measurable_id)
      (by fun_prop) measurable_const
  have hg01 : ∀ x, 0 ≤ g x ∧ g x ≤ 1 := by
    intro x
    simp only [hgdef]
    split_ifs with hx
    · have h1 : Real.exp (-(b*x)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
      have h2 : 0 < Real.exp (-(b*x)) := Real.exp_pos _
      constructor <;> linarith
    · exact ⟨le_refl _, zero_le_one⟩
  rw [integral_map hX hgm.aestronglyMeasurable, integral_map hY hgm.aestronglyMeasurable]
  have hiX : Integrable (fun w => g (X w)) P :=
    Integrable.of_bound (hgm.comp_aemeasurable hX).aestronglyMeasurable 1
      (Eventually.of_forall fun w => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hg01 _).1]; exact (hg01 _).2)
  have hiY : Integrable (fun w => g (Y w)) P :=
    Integrable.of_bound (hgm.comp_aemeasurable hY).aestronglyMeasurable 1
      (Eventually.of_forall fun w => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hg01 _).1]; exact (hg01 _).2)
  have hA : MeasurableSet {w | C w = 0} := hC (measurableSet_singleton 0)
  rw [← integral_sub hiX hiY]
  refine (abs_integral_le_integral_abs).trans ?_
  have hbound : (fun w => |g (X w) - g (Y w)|) ≤ᵐ[P] ({w | C w = 0}ᶜ).indicator 1 := by
    filter_upwards [hAdd] with w hw
    by_cases hc : C w = 0
    · have : X w = Y w := by rw [hw, hc, add_zero]
      have hmem : w ∉ ({w | C w = 0}ᶜ) := by simp [hc]
      rw [indicator_of_notMem hmem, this, sub_self, abs_zero]
    · have hmem : w ∈ ({w | C w = 0}ᶜ) := by simp [hc]
      rw [indicator_of_mem hmem, Pi.one_apply, abs_le]
      have := hg01 (X w); have := hg01 (Y w)
      constructor <;> linarith
  refine (integral_mono_ae (hiX.sub hiY).abs ((integrable_const (1:ℝ)).indicator hA.compl) hbound).trans ?_
  rw [integral_indicator_const _ hA.compl, smul_eq_mul, mul_one, probReal_compl_eq_one_sub hA]
  have hP : Real.exp (-r) ≤ P.real {w | C w = 0} :=
    (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).mp h0
  have := Real.add_one_le_exp (-r)
  linarith
