-- Prove2me | solution 1 for ConsumerMenuComplexity.Independent.targetCaps_formula
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T04:44:12.090149+00:00
-- url     : https://prove2.me/submissions/ca147c49-dd29-4be4-adab-904c2ec600e1

import Mathlib
import Definitions.hex_cf.hex_58.Def_ConsumerMenuComplexity_Independent_Basics
import Theorems.hex_0d.hex_e0.Thm_ConsumerMenuComplexity_Independent_firstDensity_basic
import Theorems.hex_43.hex_e4.Thm_ConsumerMenuComplexity_Independent_target_menu_facts
open MeasureTheory
open scoped NNReal ENNReal

namespace ConsumerMenuComplexity.Independent
namespace TgtCaps
open Basics

lemma measurable_targetUtility : Measurable targetUtility := by
  unfold targetUtility
  exact Measurable.ite measurableSet_Iic (by fun_prop) (by fun_prop)

/-- A two-valued step function on `(0,1)` with threshold `r ∈ [0,1]`. -/
lemma integral_step (r A B : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    ∫ w in Set.Ioo (0:ℝ) 1, (if r < w then A else B) = r * B + (1 - r) * A := by
  rw [← integral_Ioc_eq_integral_Ioo, ← Set.Ioc_union_Ioc_eq_Ioc hr0 hr1]
  have h1 : Set.EqOn (fun w : ℝ => if r < w then A else B) (fun _ => B) (Set.Ioc 0 r) := by
    intro w hw; simp only; rw [if_neg (not_lt.2 hw.2)]
  have h2 : Set.EqOn (fun w : ℝ => if r < w then A else B) (fun _ => A) (Set.Ioc r 1) := by
    intro w hw; simp only; rw [if_pos hw.1]
  rw [setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
    ((integrableOn_const measure_Ioc_lt_top.ne).congr_fun h1.symm measurableSet_Ioc)
    ((integrableOn_const measure_Ioc_lt_top.ne).congr_fun h2.symm measurableSet_Ioc),
    setIntegral_congr_fun measurableSet_Ioc h1, setIntegral_congr_fun measurableSet_Ioc h2,
    setIntegral_const, setIntegral_const]
  simp [Measure.real, Real.volume_Ioc, hr0, hr1]

lemma r_bounds {a : ℝ} (ha0 : 0 ≤ a) (ha2 : a ≤ 2) : 0 ≤ targetUtility a ∧ targetUtility a ≤ 1 := by
  unfold targetUtility; rw [if_pos ha2]; constructor <;> nlinarith

noncomputable def H0 (t : ℝ) : ℝ := if t ≤ 2 then targetUtility t * ((1 + t) / 4) else 1
noncomputable def H1 (t : ℝ) : ℝ := if t ≤ 2 then 1 - targetUtility t else 0

lemma inner0 (a : ℝ≥0) :
    ∫ w in Set.Ioo (0:ℝ) 1, targetMechanism.q (typeAt a w.toNNReal) 0 = H0 a := by
  have hcongr : Set.EqOn (fun w : ℝ => targetMechanism.q (typeAt a w.toNNReal) 0)
      (fun w => if targetUtility a < w then (0:ℝ) else
        (if (a:ℝ) ≤ 2 then (1 + a) / 4 else 1)) (Set.Ioo 0 1) := by
    intro w hw
    have hv1 : ((typeAt a w.toNNReal) 1 : ℝ) = w := Real.coe_toNNReal _ hw.1.le
    show (targetChoice (typeAt a w.toNNReal)).1 0 = _
    unfold targetChoice
    beta_reduce
    by_cases h1 : targetUtility a < w
    · rw [if_pos (show targetUtility ((typeAt a w.toNNReal) 0 : ℝ) < ((typeAt a w.toNNReal) 1 : ℝ) by
        rw [hv1]; exact h1), if_pos h1]
      simp [option]
    · rw [if_neg (show ¬ targetUtility ((typeAt a w.toNNReal) 0 : ℝ) < ((typeAt a w.toNNReal) 1 : ℝ) by
        rw [hv1]; exact h1), if_neg h1]
      by_cases h2 : (a:ℝ) ≤ 2
      · rw [if_pos (show ((typeAt a w.toNNReal) 0 : ℝ) ≤ 2 from h2)]
        try rw [if_pos h2]
        simp [tangentOption, option]
      · rw [if_neg (show ¬ ((typeAt a w.toNNReal) 0 : ℝ) ≤ 2 from h2)]
        try rw [if_neg h2]
        simp [option]
  rw [setIntegral_congr_fun measurableSet_Ioo hcongr]
  unfold H0
  by_cases h2 : (a:ℝ) ≤ 2
  · obtain ⟨hr0, hr1⟩ := r_bounds a.2 h2
    simp only [if_pos h2]
    rw [integral_step (targetUtility a) 0 ((1 + a) / 4) hr0 hr1]; ring
  · simp only [if_neg h2]
    push Not at h2
    have hr : 1 < targetUtility a := by unfold targetUtility; rw [if_neg (not_le.2 h2)]; linarith
    have hc : Set.EqOn (fun w : ℝ => if targetUtility a < w then (0:ℝ) else 1) (fun _ => 1)
        (Set.Ioo 0 1) := by
      intro w hw; simp only; rw [if_neg (by linarith [hw.2])]
    rw [setIntegral_congr_fun measurableSet_Ioo hc, setIntegral_const]
    simp [Measure.real]

lemma inner1 (a : ℝ≥0) :
    ∫ w in Set.Ioo (0:ℝ) 1, targetMechanism.q (typeAt a w.toNNReal) 1 = H1 a := by
  have hcongr : Set.EqOn (fun w : ℝ => targetMechanism.q (typeAt a w.toNNReal) 1)
      (fun w => if targetUtility a < w then (1:ℝ) else 0) (Set.Ioo 0 1) := by
    intro w hw
    have hv1 : ((typeAt a w.toNNReal) 1 : ℝ) = w := Real.coe_toNNReal _ hw.1.le
    show (targetChoice (typeAt a w.toNNReal)).1 1 = _
    unfold targetChoice
    beta_reduce
    by_cases h1 : targetUtility a < w
    · rw [if_pos (show targetUtility ((typeAt a w.toNNReal) 0 : ℝ) < ((typeAt a w.toNNReal) 1 : ℝ) by
        rw [hv1]; exact h1), if_pos h1]
      simp [option]
    · rw [if_neg (show ¬ targetUtility ((typeAt a w.toNNReal) 0 : ℝ) < ((typeAt a w.toNNReal) 1 : ℝ) by
        rw [hv1]; exact h1), if_neg h1]
      by_cases h2 : (a:ℝ) ≤ 2
      · rw [if_pos (show ((typeAt a w.toNNReal) 0 : ℝ) ≤ 2 from h2)]
        try rw [if_pos h2]
        simp [tangentOption, option]
      · rw [if_neg (show ¬ ((typeAt a w.toNNReal) 0 : ℝ) ≤ 2 from h2)]
        try rw [if_neg h2]
        simp [option]
  rw [setIntegral_congr_fun measurableSet_Ioo hcongr]
  unfold H1
  by_cases h2 : (a:ℝ) ≤ 2
  · obtain ⟨hr0, hr1⟩ := r_bounds a.2 h2
    simp only [if_pos h2]
    rw [integral_step (targetUtility a) 1 0 hr0 hr1]; ring
  · simp only [if_neg h2]
    push Not at h2
    have hr : 1 < targetUtility a := by unfold targetUtility; rw [if_neg (not_le.2 h2)]; linarith
    have hc : Set.EqOn (fun w : ℝ => if targetUtility a < w then (1:ℝ) else 0) (fun _ => 0)
        (Set.Ioo 0 1) := by
      intro w hw; simp only; rw [if_neg (by linarith [hw.2])]
    rw [setIntegral_congr_fun measurableSet_Ioo hc]
    simp

lemma measurable_H0 : Measurable H0 := by
  have := measurable_targetUtility
  unfold H0; exact Measurable.ite measurableSet_Iic (by fun_prop) measurable_const

lemma measurable_H1 : Measurable H1 := by
  have := measurable_targetUtility
  unfold H1; exact Measurable.ite measurableSet_Iic (by fun_prop) measurable_const

lemma H0_bound (t : ℝ) (ht : 0 ≤ t) : |H0 t| ≤ 1 := by
  unfold H0; split_ifs with h
  · obtain ⟨hr0, hr1⟩ := r_bounds ht h
    rw [abs_le]; constructor <;> nlinarith
  · simp

lemma H1_bound (t : ℝ) (ht : 0 ≤ t) : |H1 t| ≤ 1 := by
  unfold H1; split_ifs with h
  · obtain ⟨hr0, hr1⟩ := r_bounds ht h
    rw [abs_le]; constructor <;> linarith
  · simp

/-- Reduce a supply of the target mechanism to a one-dimensional integral. -/
lemma supply_eq (i : Fin 2) (H : ℝ → ℝ) (hH : Measurable H)
    (hinner : ∀ a : ℝ≥0, ∫ w in Set.Ioo (0:ℝ) 1, targetMechanism.q (typeAt a w.toNNReal) i = H a) :
    targetCaps i = ∫ t in Set.Ioi (0:ℝ), firstDensity t * H t := by
  obtain ⟨-, -, hdens, hP1, hPu, -, -, -⟩ := firstDensity_basic
  obtain ⟨-, hAdm, -⟩ := target_menu_facts
  have hq := measurable_q hAdm i
  unfold targetCaps supply constructedPrior
  rw [integral_productLaw _ _ _ hq.aestronglyMeasurable]
  have hF : Integrable (fun p : ℝ≥0 × ℝ≥0 => targetMechanism.q (typeAt p.1 p.2) i)
      (firstLaw.prod uniformLaw) := by
    refine Integrable.of_bound (hq.comp measurable_typeAt).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun p => ?_)
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨by linarith [q_nonneg hAdm (typeAt p.1 p.2) i], q_le_one hAdm _ _⟩
  rw [integral_prod _ hF]
  have hg : (fun a : ℝ≥0 => ∫ b, targetMechanism.q (typeAt a b) i ∂uniformLaw) =
      fun a : ℝ≥0 => H a := by
    funext a
    rw [integral_uniformLaw (fun b => targetMechanism.q (typeAt a b) i)
      (by exact hq.comp (measurable_typeAt.comp (measurable_const.prodMk measurable_id))), hinner]
  rw [hg, show firstLaw = densityLaw firstDensity from rfl,
    integral_densityLaw _ hdens (fun a : ℝ≥0 => H a) (hH.comp NNReal.continuous_coe.measurable)]
  refine setIntegral_congr_fun measurableSet_Ioi (fun t ht => ?_)
  simp [Real.coe_toNNReal _ (le_of_lt ht)]

end TgtCaps
end ConsumerMenuComplexity.Independent

open ConsumerMenuComplexity.Independent ConsumerMenuComplexity.Independent.Basics
  ConsumerMenuComplexity.Independent.TgtCaps

theorem solution :
    ValidCaps targetCaps ∧
    targetCaps 0 = (∫ v in Set.Ioo (0 : ℝ) 2, firstDensity v * targetUtility v * ((1 + v) / 4)) +
        (∫ v in Set.Ioi (2 : ℝ), firstDensity v) ∧
    targetCaps 1 = (∫ v in Set.Ioo (0 : ℝ) 2, firstDensity v * (1 - targetUtility v)) := by
  obtain ⟨hint, -, hdens, hP1, hPu, -, -, -⟩ := firstDensity_basic
  obtain ⟨-, hAdm, -⟩ := target_menu_facts
  have hfint : Integrable firstDensity := hint.const_mul _
  have hfm : Measurable firstDensity := hdens.1
  have hfnn := hdens.2.1
  have intH : ∀ H : ℝ → ℝ, Measurable H → (∀ t, 0 ≤ t → |H t| ≤ 1) → ∀ s ⊆ Set.Ioi (0:ℝ),
      MeasurableSet s → IntegrableOn (fun t => firstDensity t * H t) s := by
    intro H hH hb s hs hsm
    refine hfint.integrableOn.mono' (hfm.mul hH).aestronglyMeasurable ?_
    rw [ae_restrict_iff' hsm]
    refine Filter.Eventually.of_forall fun t ht => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hfnn t)]
    have := hb t (le_of_lt (hs ht))
    nlinarith [hfnn t, abs_nonneg (H t)]
  have hsplit : ∀ H : ℝ → ℝ, Measurable H → (∀ t, 0 ≤ t → |H t| ≤ 1) →
      ∫ t in Set.Ioi (0:ℝ), firstDensity t * H t =
        (∫ t in Set.Ioc (0:ℝ) 2, firstDensity t * H t) + ∫ t in Set.Ioi (2:ℝ), firstDensity t * H t := by
    intro H hH hb
    rw [← Set.Ioc_union_Ioi_eq_Ioi (by norm_num : (0:ℝ) ≤ 2)]
    refine setIntegral_union ?_ measurableSet_Ioi
      (intH H hH hb _ Set.Ioc_subset_Ioi_self measurableSet_Ioc)
      (intH H hH hb _ (Set.Ioi_subset_Ioi (by norm_num)) measurableSet_Ioi)
    exact Set.disjoint_left.2 fun x hx hy => absurd hx.2 (not_le.2 hy)
  refine ⟨?_, ?_, ?_⟩
  · haveI := hP1; haveI := hPu
    haveI : IsProbabilityMeasure constructedPrior := productLaw_isProb _ _
    have hq : ∀ i, Integrable (fun v => targetMechanism.q v i) constructedPrior := by
      intro i
      refine Integrable.of_bound (measurable_q hAdm i).aestronglyMeasurable 1
        (Filter.Eventually.of_forall fun v => ?_)
      rw [Real.norm_eq_abs, abs_le]
      exact ⟨by linarith [q_nonneg hAdm v i], q_le_one hAdm _ _⟩
    intro i
    unfold targetCaps supply
    refine ⟨integral_nonneg fun v => q_nonneg hAdm v i, ?_⟩
    have := integral_mono (hq i) (integrable_const (1:ℝ)) (fun v => q_le_one hAdm v i)
    simpa using this
  · rw [supply_eq 0 H0 measurable_H0 inner0, hsplit H0 measurable_H0 H0_bound,
      ← integral_Ioc_eq_integral_Ioo]
    congr 1
    · refine setIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
      simp only [H0, if_pos ht.2]; ring
    · refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
      simp only [H0, if_neg (not_le.2 (show (2:ℝ) < t from ht))]; ring
  · rw [supply_eq 1 H1 measurable_H1 inner1, hsplit H1 measurable_H1 H1_bound,
      ← integral_Ioc_eq_integral_Ioo]
    have : ∫ t in Set.Ioi (2:ℝ), firstDensity t * H1 t = 0 := by
      rw [setIntegral_congr_fun measurableSet_Ioi (g := fun _ => 0)]
      · simp
      · intro t ht; simp only [H1, if_neg (not_le.2 (show (2:ℝ) < t from ht))]; ring
    rw [this, add_zero]
    refine setIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
    simp only [H1, if_pos ht.2]
