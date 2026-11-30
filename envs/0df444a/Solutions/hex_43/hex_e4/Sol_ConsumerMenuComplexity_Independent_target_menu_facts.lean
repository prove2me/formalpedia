-- Prove2me | solution 1 for ConsumerMenuComplexity.Independent.target_menu_facts
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T03:48:25.77353+00:00
-- url     : https://prove2.me/submissions/96f0a189-d90a-4edb-b0cf-31d902898b67

import Mathlib
import Definitions.hex_cf.hex_58.Def_ConsumerMenuComplexity_Independent_Basics
open MeasureTheory
open scoped NNReal ENNReal

namespace ConsumerMenuComplexity.Independent
namespace TgtAux
open Basics

lemma ou_option (a b p : ℝ) (v : TypeSpace) :
    optionUtility (option a b p) v = a * (v 0 : ℝ) + b * (v 1 : ℝ) - p := by
  simp [optionUtility_eq, option]

lemma targetUtility_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ targetUtility x := by
  unfold targetUtility; split_ifs with h
  · positivity
  · push Not at h; linarith

lemma tangent_le {t x : ℝ} (ht0 : 0 ≤ t) (ht2 : t ≤ 2) (hx : 0 ≤ x) :
    (1 + t) / 4 * x - t ^ 2 / 8 ≤ targetUtility x := by
  unfold targetUtility; split_ifs with h
  · nlinarith [sq_nonneg (x - t)]
  · push Not at h
    nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ 2 - t) (by linarith : (0:ℝ) ≤ 2 * x - t - 2)]

lemma tangent_eq {x : ℝ} (hx2 : x ≤ 2) :
    (1 + x) / 4 * x - x ^ 2 / 8 = targetUtility x := by
  unfold targetUtility; rw [if_pos hx2]; ring

lemma one_le {x : ℝ} : x - 1 ≤ targetUtility x := by
  unfold targetUtility; split_ifs with h
  · nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ 2 - x) (by linarith : (0:ℝ) ≤ 4 - x)]
  · linarith

lemma one_eq {x : ℝ} (h : ¬ x ≤ 2) : x - 1 = targetUtility x := by
  unfold targetUtility; rw [if_neg h]

lemma selected_eq (v : TypeSpace) : selected targetMechanism v = targetChoice v := rfl

lemma utility_target (v : TypeSpace) :
    utility targetMechanism v = max (targetUtility (v 0)) (v 1) := by
  rw [utility_eq_optionUtility, selected_eq]
  have hx : (0:ℝ) ≤ v 0 := (v 0).2
  unfold targetChoice
  split_ifs with h1 h2
  · rw [ou_option]; rw [max_eq_right h1.le]; ring
  · push Not at h1
    rw [tangentOption, ou_option, max_eq_left h1, ← tangent_eq h2]; ring
  · push Not at h1
    rw [ou_option, max_eq_left h1, ← one_eq h2]; ring

lemma measurable_targetUtility : Measurable targetUtility := by
  unfold targetUtility
  exact Measurable.ite measurableSet_Iic (by fun_prop) (by fun_prop)

lemma measurable_targetChoice : Measurable targetChoice := by
  have hs : MeasurableSet {v : TypeSpace | targetUtility (v 0 : ℝ) < (v 1 : ℝ)} := by
    apply measurableSet_lt
    · exact measurable_targetUtility.comp (by fun_prop)
    · fun_prop
  have hs2 : MeasurableSet {v : TypeSpace | (v 0 : ℝ) ≤ 2} := by
    apply measurableSet_le <;> fun_prop
  unfold targetChoice
  refine Measurable.ite hs measurable_const (Measurable.ite hs2 ?_ measurable_const)
  unfold tangentOption option
  refine Measurable.prodMk ?_ (by fun_prop)
  apply measurable_pi_lambda
  intro i; fin_cases i
  · simp; fun_prop
  · simp

end TgtAux
end ConsumerMenuComplexity.Independent

open ConsumerMenuComplexity.Independent ConsumerMenuComplexity.Independent.Basics
  ConsumerMenuComplexity.Independent.TgtAux

theorem solution :
    ValidMenu targetMenu ∧ Admissible targetMechanism ∧ Selects targetMenu targetMechanism ∧
    Structured targetMenu 1 ∧
    (∀ v : TypeSpace, utility targetMechanism v = max (targetUtility (v 0)) (v 1)) ∧
    (∀ a : ℝ≥0, utility targetMechanism (typeAt a 0) = targetUtility a) := by
  have hV : ValidMenu targetMenu := by
    refine ⟨Or.inl (Or.inr (Or.inr rfl)), ?_⟩
    rintro o ((⟨t, ht0, ht2, rfl⟩ | rfl | rfl) | ho)
    · refine ⟨fun i => ?_, ?_, ?_⟩
      · fin_cases i
        · simp [tangentOption, option]; constructor <;> linarith
        · simp [tangentOption, option]
      · simp [tangentOption, option]; linarith
      · simp [tangentOption, option]; positivity
    · refine ⟨fun i => ?_, ?_, ?_⟩
      · fin_cases i <;> simp [option]
      · simp [option]
      · simp [option]
    · refine ⟨fun i => ?_, ?_, ?_⟩
      · fin_cases i <;> simp [nullOption, option]
      · simp [nullOption, option]
      · simp [nullOption, option]
    · rw [Set.mem_singleton_iff] at ho; subst ho
      refine ⟨fun i => ?_, ?_, ?_⟩
      · fin_cases i <;> simp [option]
      · simp [option]
      · simp [option]
  have hSel : Selects targetMenu targetMechanism := by
    intro v
    have hx : (0:ℝ) ≤ v 0 := (v 0).2
    refine ⟨?_, ?_⟩
    · rw [selected_eq]; unfold targetChoice
      split_ifs with h1 h2
      · exact Or.inr rfl
      · exact Or.inl (Or.inl ⟨v 0, hx, h2, rfl⟩)
      · exact Or.inl (Or.inr (Or.inl rfl))
    · rw [utility_target]
      rintro o ((⟨t, ht0, ht2, rfl⟩ | rfl | rfl) | ho)
      · rw [tangentOption, ou_option]
        have := tangent_le ht0 ht2 hx
        exact le_max_of_le_left (by linarith)
      · rw [ou_option]; exact le_max_of_le_left (by linarith [one_le (x := (v 0 : ℝ))])
      · rw [nullOption, ou_option]; exact le_max_of_le_left (by linarith [targetUtility_nonneg hx])
      · rw [Set.mem_singleton_iff] at ho; subst ho
        rw [ou_option]; exact le_max_of_le_right (by linarith)
  have hm := measurable_targetChoice
  refine ⟨hV, admissible_of_selects hV hSel (measurable_fst.comp hm) (measurable_snd.comp hm),
    hSel, ?_, utility_target, ?_⟩
  · refine ⟨zero_le_one, le_rfl, ?_, Or.inr rfl, ?_⟩
    · rintro o ((⟨t, ht0, ht2, rfl⟩ | rfl | rfl) | ho)
      · right; simp [tangentOption, option]
      · right; simp [option]
      · right; simp [nullOption, option]
      · rw [Set.mem_singleton_iff] at ho; subst ho; left; simp [option]
    · rintro o ((⟨t, ht0, ht2, rfl⟩ | rfl | rfl) | ho) h
      · simp [tangentOption, option] at h
      · simp [option] at h
      · simp [nullOption, option] at h
      · exact ho
  · intro a
    rw [utility_target]
    simp only [typeAt_zero, typeAt_one, NNReal.coe_zero]
    exact max_eq_left (targetUtility_nonneg a.2)
