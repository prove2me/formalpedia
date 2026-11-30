-- Prove2me | solution 1 for ConsumerMenuComplexity.Independent.axis_mem_priorSupport
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T03:44:31.829665+00:00
-- url     : https://prove2.me/submissions/0f04bf62-2de0-457f-8260-d6d1eb613500

import Mathlib
import Definitions.hex_cf.hex_58.Def_ConsumerMenuComplexity_Independent_Basics
import Theorems.hex_0d.hex_e0.Thm_ConsumerMenuComplexity_Independent_firstDensity_basic
open MeasureTheory
open scoped NNReal ENNReal

namespace ConsumerMenuComplexity.Independent
namespace TgtSupp
open Basics

lemma firstLaw_pos (A : Set ℝ≥0) (hA : IsOpen A) (a : ℝ≥0) (ha : 0 < a) (haA : a ∈ A) :
    firstLaw A ≠ 0 := by
  have hfpos := firstDensity_basic.2.2.2.2.2.2.2
  have hfm : Measurable firstDensity := firstDensity_basic.2.2.1.1
  unfold firstLaw densityLaw
  rw [Measure.map_apply measurable_real_toNNReal hA.measurableSet]
  have hP : IsOpen (Real.toNNReal ⁻¹' A) := hA.preimage continuous_real_toNNReal
  have haP : (a:ℝ) ∈ Real.toNNReal ⁻¹' A := by simp [haA]
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hP a haP
  rw [Ne, withDensity_apply_eq_zero' hfm.ennreal_ofReal.aemeasurable]
  intro h0
  have ha' : (0:ℝ) < a := by exact_mod_cast ha
  have hsub : Set.Ioo (a:ℝ) (a + min ε a) ⊆
      {x | ENNReal.ofReal (firstDensity x) ≠ 0} ∩ Real.toNNReal ⁻¹' A := by
    intro x hx
    refine ⟨?_, hball ?_⟩
    · simp only [Set.mem_setOf_eq, ne_eq, ENNReal.ofReal_eq_zero, not_le]
      exact hfpos x (ha'.trans hx.1)
    · rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (by linarith [hx.1])]
      linarith [hx.2, min_le_left ε (a:ℝ)]
  have := measure_mono_null hsub h0
  rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero] at this
  have : 0 < min ε (a:ℝ) := lt_min hε ha'
  linarith

lemma uniformLaw_pos (B : Set ℝ≥0) (hB : IsOpen B) (hB0 : (0:ℝ≥0) ∈ B) : uniformLaw B ≠ 0 := by
  unfold uniformLaw
  rw [Measure.map_apply measurable_real_toNNReal hB.measurableSet,
    Measure.restrict_apply (hB.preimage continuous_real_toNNReal).measurableSet]
  have hP : IsOpen (Real.toNNReal ⁻¹' B) := hB.preimage continuous_real_toNNReal
  have h0P : (0:ℝ) ∈ Real.toNNReal ⁻¹' B := by simp [hB0]
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hP 0 h0P
  intro h0
  have hsub : Set.Ioo (0:ℝ) (min ε 1) ⊆ Real.toNNReal ⁻¹' B ∩ Set.Ioo 0 1 := by
    intro x hx
    refine ⟨hball ?_, hx.1, lt_of_lt_of_le hx.2 (min_le_right _ _)⟩
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hx.1]
    exact lt_of_lt_of_le hx.2 (min_le_left _ _)
  have := measure_mono_null hsub h0
  rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero] at this
  have : 0 < min ε (1:ℝ) := lt_min hε one_pos
  linarith

end TgtSupp
end ConsumerMenuComplexity.Independent

open ConsumerMenuComplexity.Independent ConsumerMenuComplexity.Independent.Basics
  ConsumerMenuComplexity.Independent.TgtSupp

theorem solution (a : ℝ≥0) (ha : 0 < a) :
    typeAt a 0 ∈ priorSupport constructedPrior := by
  intro U hU haU
  have hT : Continuous (fun p : ℝ≥0 × ℝ≥0 => typeAt p.1 p.2) := by
    apply continuous_pi; intro i; fin_cases i
    · exact continuous_fst
    · exact continuous_snd
  have hP : IsOpen ((fun p : ℝ≥0 × ℝ≥0 => typeAt p.1 p.2) ⁻¹' U) := hU.preimage hT
  obtain ⟨A, B, hA, hB, haA, h0B, hAB⟩ := isOpen_prod_iff.1 hP a 0 haU
  unfold constructedPrior productLaw
  rw [Measure.map_apply measurable_typeAt hU.measurableSet]
  intro h0
  haveI := Basics.uniformLaw_isProb
  have := measure_mono_null hAB h0
  rw [Measure.prod_prod, mul_eq_zero] at this
  rcases this with h | h
  · exact firstLaw_pos A hA a ha haA h
  · exact uniformLaw_pos B hB h0B h
