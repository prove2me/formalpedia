-- Prove2me | solution 1 for ConsumerMenuComplexity.Independent.lemma_B_2
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T03:51:18.995237+00:00
-- url     : https://prove2.me/submissions/75386d34-ffe9-45d7-9019-3efb7a241c88

import Mathlib
import Definitions.hex_cf.hex_58.Def_ConsumerMenuComplexity_Independent_Basics
import Theorems.hex_e7.hex_67.Thm_ConsumerMenuComplexity_Independent_lagrangian_structured_formula
import Theorems.hex_43.hex_e4.Thm_ConsumerMenuComplexity_Independent_target_menu_facts
import Theorems.hex_0d.hex_e0.Thm_ConsumerMenuComplexity_Independent_firstDensity_basic
import Theorems.hex_7c.hex_7e.Thm_ConsumerMenuComplexity_Independent_firstDensity_conditions
open MeasureTheory
open scoped NNReal ENNReal

namespace ConsumerMenuComplexity.Independent
namespace B2Aux
lemma ind_integral (a b r : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    ∫ w in Set.Ioo (0:ℝ) 1, Set.indicator (Set.Iio r) (fun w => a - b * w) w =
      a * r - b * r ^ 2 / 2 := by
  rw [setIntegral_indicator measurableSet_Iio]
  have hset : Set.Ioo (0:ℝ) 1 ∩ Set.Iio r = Set.Ioo 0 r := by
    ext w; simp only [Set.mem_inter_iff, Set.mem_Ioo, Set.mem_Iio]
    constructor
    · rintro ⟨⟨h1, _⟩, h3⟩; exact ⟨h1, h3⟩
    · rintro ⟨h1, h2⟩; exact ⟨⟨h1, by linarith⟩, h2⟩
  rw [hset, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hr0]
  have hb : IntervalIntegrable (fun x : ℝ => b * x) volume 0 r := by
    apply Continuous.intervalIntegrable; fun_prop
  rw [intervalIntegral.integral_sub intervalIntegrable_const hb]
  rw [intervalIntegral.integral_const, intervalIntegral.integral_const_mul, integral_id]
  simp; ring

lemma E_lower (u d r : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    u * r - d * r ^ 2 / 2 ≤ ∫ w in Set.Ioo (0:ℝ) 1, max (u - d * w) 0 := by
  rw [← ind_integral u d r hr0 hr1]
  apply integral_mono
  · exact ((continuous_const.sub (continuous_const.mul continuous_id)).integrableOn_Icc.mono_set
      Set.Ioo_subset_Icc_self).indicator measurableSet_Iio
  · exact ((by fun_prop : Continuous (fun w : ℝ => max (u - d * w) 0)).integrableOn_Icc.mono_set
      Set.Ioo_subset_Icc_self)
  · intro w
    by_cases h : w < r
    · simp [Set.indicator, h]
    · simp [Set.indicator, h]

lemma E_eq (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    ∫ w in Set.Ioo (0:ℝ) 1, max (r - 1 * w) 0 = r ^ 2 / 2 := by
  have : (fun w : ℝ => max (r - 1 * w) 0) = Set.indicator (Set.Iio r) (fun w => r - 1 * w) := by
    funext w
    by_cases h : w < r
    · simp [Set.indicator, h]; linarith
    · simp [Set.indicator, h]; linarith
  rw [this, ind_integral r 1 r hr0 hr1]; ring

end B2Aux
end ConsumerMenuComplexity.Independent

open ConsumerMenuComplexity.Independent ConsumerMenuComplexity.Independent.Basics
  ConsumerMenuComplexity.Independent.B2Aux

theorem solution (d : ℝ) (S : Set ConsumerMenuComplexity.Independent.Option) (M : Mechanism)
    (hS : ValidMenu S) (hM : Admissible M) (hchoice : Selects S M)
    (hstructured : Structured S d) :
    lagrangian constructedPrior chosenCosts M ≤
      (d : EReal) * lagrangian constructedPrior chosenCosts targetMechanism ∧
    (d < 1 → lagrangian constructedPrior chosenCosts M <
      lagrangian constructedPrior chosenCosts targetMechanism) := by
  obtain ⟨-, -, hdens, -, -, -, -, -⟩ := firstDensity_basic
  obtain ⟨hF1, hF2, hF3, hF4⟩ := firstDensity_conditions
  obtain ⟨hVM, hAdm, hSel, hStr, -, hUaxis⟩ := target_menu_facts
  have hd0 : 0 ≤ d := hstructured.1
  have hLM := lagrangian_structured_formula firstDensity hdens hF1 hF2 (1/8) d S M hS hM hchoice
    hstructured
  have hLs := lagrangian_structured_formula firstDensity hdens hF1 hF2 (1/8) 1 targetMenu
    targetMechanism hVM hAdm hSel hStr
  have e1 : lagrangian constructedPrior chosenCosts M =
      lagrangian (productLaw (densityLaw firstDensity) uniformLaw) ![1, 1/8] M := rfl
  have e2 : lagrangian constructedPrior chosenCosts targetMechanism =
      lagrangian (productLaw (densityLaw firstDensity) uniformLaw) ![1, 1/8] targetMechanism := rfl
  rw [e1, e2, hLM.2, hLs.2]
  set f := firstDensity with hf
  set gM : ℝ → ℝ := fun t => (f t + deriv f t) *
      (∫ w in Set.Ioo (0:ℝ) 1, max (utility M (typeAt t.toNNReal 0) - d * w) 0) +
      1 / 8 * f t * min d (utility M (typeAt t.toNNReal 0)) with hgM
  set gS : ℝ → ℝ := fun t => (f t + deriv f t) *
      (∫ w in Set.Ioo (0:ℝ) 1, max (utility targetMechanism (typeAt t.toNNReal 0) - 1 * w) 0) +
      1 / 8 * f t * min 1 (utility targetMechanism (typeAt t.toNNReal 0)) with hgS
  have hintM : Integrable gM (volume.restrict (Set.Ioi 0)) := hLM.1
  have hintS : Integrable gS (volume.restrict (Set.Ioi 0)) := hLs.1
  have hfnn : ∀ t, 0 ≤ f t := hdens.2.1
  -- a.e. facts
  have h3 : ∀ᵐ t ∂(volume : Measure ℝ), t ∈ Set.Ioo (0:ℝ) 2 →
      (f t + deriv f t) * targetUtility t + 1 / 8 * f t = 0 :=
    (ae_restrict_iff' measurableSet_Ioo).1 hF3.2
  have h4 : ∀ᵐ t ∂(volume : Measure ℝ), t ∈ Set.Ioi (2:ℝ) → f t + deriv f t = 0 :=
    (ae_restrict_iff' measurableSet_Ioi).1 hF4
  have h2 : ∀ᵐ t ∂(volume : Measure ℝ), t ≠ 2 := by
    rw [ae_iff]; simp
  have key : ∀ᵐ t ∂(volume : Measure ℝ), t ∈ Set.Ioi (0:ℝ) →
      gM t ≤ d * gS t ∧ 0 ≤ gS t := by
    filter_upwards [h3, h4, h2] with t h3 h4 h2 ht
    have ht0 : 0 < t := ht
    have hu0 : 0 ≤ utility M (typeAt t.toNNReal 0) := utility_nonneg hM _
    have hus : utility targetMechanism (typeAt t.toNNReal 0) = targetUtility t := by
      rw [hUaxis, Real.coe_toNNReal t ht0.le]
    simp only [hgM, hgS]
    rw [hus]
    set u := utility M (typeAt t.toNNReal 0)
    have hft := hfnn t
    rcases lt_or_gt_of_ne h2 with hlt | hgt
    · have hr : targetUtility t = t / 4 + t ^ 2 / 8 := by
        rw [targetUtility, if_pos hlt.le]
      set r := targetUtility t with hrdef
      have hr0 : 0 < r := by rw [hr]; positivity
      have hr1 : r < 1 := by rw [hr]; nlinarith
      have h3' := h3 ⟨ht0, hlt⟩
      have hneg : f t + deriv f t ≤ 0 := by
        by_contra hc; push Not at hc
        have : 0 < (f t + deriv f t) * r := mul_pos hc hr0
        linarith
      have hE := E_lower u d r hr0.le hr1.le
      have hES := E_eq r hr0.le hr1.le
      rw [hES, min_eq_right hr1.le]
      have hgSv : (f t + deriv f t) * (r ^ 2 / 2) + 1 / 8 * f t * r = 1 / 8 * f t * r / 2 := by
        linear_combination (r / 2) * h3'
      rw [hgSv]
      refine ⟨?_, by positivity⟩
      have step1 : (f t + deriv f t) * (∫ w in Set.Ioo (0:ℝ) 1, max (u - d * w) 0) ≤
          (f t + deriv f t) * (u * r - d * r ^ 2 / 2) :=
        mul_le_mul_of_nonpos_left hE hneg
      have step2 : (f t + deriv f t) * (u * r - d * r ^ 2 / 2) =
          -(1 / 8 * f t) * u + d * r / 2 * (1 / 8 * f t) := by
        linear_combination (u - d * r / 2) * h3'
      have hmin : min d u ≤ u := min_le_right _ _
      have : 1 / 8 * f t * min d u ≤ 1 / 8 * f t * u :=
        mul_le_mul_of_nonneg_left hmin (by positivity)
      nlinarith
    · have h4' := h4 hgt
      have hr : targetUtility t = t - 1 := by
        rw [targetUtility, if_neg (not_le.2 hgt)]
      rw [h4', hr, zero_mul, zero_mul, zero_add, zero_add, min_eq_left (show (1:ℝ) ≤ t - 1 by linarith)]
      refine ⟨?_, by positivity⟩
      have : 1 / 8 * f t * min d u ≤ 1 / 8 * f t * d :=
        mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)
      linarith
  have keyR : ∀ᵐ t ∂(volume.restrict (Set.Ioi (0:ℝ))), gM t ≤ d * gS t ∧ 0 ≤ gS t :=
    (ae_restrict_iff' measurableSet_Ioi).2 key
  have hmono : ∫ t in Set.Ioi (0:ℝ), gM t ≤ ∫ t in Set.Ioi (0:ℝ), d * gS t :=
    integral_mono_ae hintM (hintS.const_mul d) (keyR.mono fun t ht => ht.1)
  rw [integral_const_mul] at hmono
  have hSnn : 0 ≤ ∫ t in Set.Ioi (0:ℝ), gS t :=
    integral_nonneg_of_ae (keyR.mono fun t ht => ht.2)
  set A := ∫ t in Set.Ioi (0:ℝ), gM t
  set B := ∫ t in Set.Ioi (0:ℝ), gS t
  constructor
  · rw [← EReal.coe_mul]
    exact_mod_cast (by nlinarith : d * (1 / 2 - 1 / 8) + A ≤ d * (1 * (1 / 2 - 1 / 8) + B))
  · intro hd1
    exact_mod_cast (by nlinarith : d * (1 / 2 - 1 / 8) + A < 1 * (1 / 2 - 1 / 8) + B)
