-- Prove2me | solution 1 for ConsumerMenuComplexity.Independent.theorem_5_6
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T04:09:50.086843+00:00
-- url     : https://prove2.me/submissions/3becadba-a2b6-471f-8c7c-00db761dd37a

import Mathlib
import Theorems.hex_06.hex_33.Thm_ConsumerMenuComplexity_Independent_lemma_5_2
import Theorems.hex_50.hex_01.Thm_ConsumerMenuComplexity_Independent_lemma_5_3
import Theorems.hex_c5.hex_cb.Thm_ConsumerMenuComplexity_Independent_lemma_5_4
import Theorems.hex_6b.hex_3c.Thm_ConsumerMenuComplexity_Independent_lemma_B_1
import Theorems.hex_20.hex_8c.Thm_ConsumerMenuComplexity_Independent_lemma_B_2
import Theorems.hex_0d.hex_e0.Thm_ConsumerMenuComplexity_Independent_firstDensity_basic
import Theorems.hex_7c.hex_7e.Thm_ConsumerMenuComplexity_Independent_firstDensity_conditions
import Theorems.hex_43.hex_e4.Thm_ConsumerMenuComplexity_Independent_target_menu_facts
import Theorems.hex_3e.hex_5f.Thm_ConsumerMenuComplexity_Independent_axis_mem_priorSupport
open MeasureTheory
open scoped NNReal ENNReal

namespace ConsumerMenuComplexity.Independent
namespace Sol56
open Basics

lemma validMenu_project {S : Set Option} (hS : ValidMenu S) : ValidMenu (projectMenu S) := by
  refine ⟨⟨nullOption, hS.1, Or.inl ?_⟩, ?_⟩
  · simp [nullOption, option]
  · rintro o ⟨a, ha, rfl | rfl⟩
    · obtain ⟨h1, h2, h3⟩ := hS.2 a ha
      refine ⟨fun i => ?_, ?_, ?_⟩
      · fin_cases i <;> simp [option, h1 0]
      · simp [option, (h1 0).2]
      · simpa [option] using h3
    · obtain ⟨h1, h2, h3⟩ := hS.2 a ha
      refine ⟨fun i => ?_, ?_, ?_⟩
      · fin_cases i <;> simp [option, h1 1]
      · simp [option, (h1 1).2]
      · simpa [option] using h3

lemma validMenu_free {S : Set Option} {M : Mechanism} (hS : ValidMenu S)
    (hd : 0 ≤ freeProbability M ∧ freeProbability M ≤ 1) : ValidMenu (freeMenu S M) := by
  refine ⟨Or.inl ⟨hS.1, by simp [nullOption, option]⟩, ?_⟩
  rintro o (⟨ho, _⟩ | ho)
  · exact hS.2 o ho
  · rw [Set.mem_singleton_iff] at ho; subst ho
    refine ⟨fun i => ?_, ?_, ?_⟩
    · fin_cases i <;> simp [option, hd.1, hd.2]
    · simp [option, hd.2]
    · simp [option]

lemma madeFree_axis {M : Mechanism} (hM : Admissible M) (a : ℝ≥0) :
    utility (madeFree M) (typeAt a 0) = utility M (typeAt a 0) := by
  have hIR := utility_nonneg hM (typeAt a 0)
  have hv : typeAt ((typeAt a 0) 0) 0 = typeAt a 0 := rfl
  rw [utility_eq, utility_eq]
  simp only [madeFree, freeChoice, typeAt_zero, typeAt_one, NNReal.coe_zero, mul_zero,
    add_zero]
  split_ifs with h1 h2
  · simp [selected]
  · simp [option]
  · simp only [option, Matrix.cons_val_zero, zero_mul, sub_zero]
    have e := utility_eq M (typeAt a 0)
    simp only [typeAt_zero, typeAt_one, NNReal.coe_zero, mul_zero, add_zero] at e
    push Not at h2
    linarith

lemma ereal_mul_le {d : ℝ} (hd0 : 0 ≤ d) (hd1 : d ≤ 1) {x : EReal} (hx : 0 ≤ x) :
    (d : EReal) * x ≤ x := by
  induction x using EReal.rec with
  | bot => exact absurd hx (by simp)
  | top =>
    rcases eq_or_lt_of_le hd0 with h | h
    · subst h; simp
    · rw [EReal.coe_mul_top_of_pos (by exact_mod_cast h)]
  | coe x =>
    have hx' : 0 ≤ x := by exact_mod_cast hx
    rw [← EReal.coe_mul]; exact_mod_cast (by nlinarith : d * x ≤ x)

/-- The null mechanism. -/
noncomputable def nullMech : Mechanism where
  q _ := ![0, 0]
  s _ := 0

lemma nullMech_facts : ValidMenu {nullOption} ∧ Admissible nullMech ∧
    Selects {nullOption} nullMech ∧ Structured {nullOption} 0 := by
  have hV : ValidMenu {nullOption} := by
    refine ⟨rfl, ?_⟩
    rintro o ho; rw [Set.mem_singleton_iff] at ho; subst ho
    refine ⟨fun i => ?_, ?_, ?_⟩
    · fin_cases i <;> simp [nullOption, option]
    · simp [nullOption, option]
    · simp [nullOption, option]
  have hS : Selects {nullOption} nullMech := by
    intro v
    refine ⟨rfl, ?_⟩
    rintro o ho; rw [Set.mem_singleton_iff] at ho; subst ho
    simp [optionUtility, nullOption, option, utility, nullMech,
      MultiItemRev.BundlingOpt.buyerPayoff]
  refine ⟨hV, admissible_of_selects hV hS measurable_const measurable_const, hS, ?_⟩
  refine ⟨le_rfl, zero_le_one, ?_, rfl, ?_⟩
  · rintro o ho; rw [Set.mem_singleton_iff] at ho; subst ho; left; simp [nullOption, option]
  · rintro o ho h; rw [Set.mem_singleton_iff] at ho; subst ho; simp [nullOption, option] at h

lemma lagrangian_nullMech (μ : Measure TypeSpace) (cost : Fin 2 → ℝ) :
    lagrangian μ cost nullMech = 0 := by
  have hu : ∀ v, utility nullMech v = 0 := by
    intro v; simp [utility, nullMech, MultiItemRev.BundlingOpt.buyerPayoff]
  simp only [lagrangian, expectedUtility, supply, hu, ENNReal.ofReal_zero, lintegral_const,
    zero_mul]
  simp [nullMech]

end Sol56
end ConsumerMenuComplexity.Independent

open ConsumerMenuComplexity.Independent ConsumerMenuComplexity.Independent.Basics
  ConsumerMenuComplexity.Independent.Sol56

theorem solution :
    Integrable rawDensity ∧ 0 < (∫ v : ℝ, rawDensity v) ∧
    IsDensity firstDensity ∧ F1 firstDensity ∧ F2 firstDensity ∧
    F3 firstDensity (1 / 8) ∧ F4 firstDensity ∧
    IsProbabilityMeasure firstLaw ∧ IsProbabilityMeasure uniformLaw ∧
    ValidMenu targetMenu ∧ Selects targetMenu targetMechanism ∧
    (∀ v : TypeSpace, utility targetMechanism v = max (targetUtility (v 0)) (v 1)) ∧
    LOptimal constructedPrior chosenCosts targetMechanism ∧
    (∀ M : Mechanism, LOptimal constructedPrior chosenCosts M →
      (∀ a : ℝ≥0, 0 < a → a < 2 → utility M (typeAt a 0) = (a : ℝ) / 4 + (a : ℝ) ^ 2 / 8) ∧
      (nonNullOptions constructedPrior M).Infinite) ∧
    (∀ M : Mechanism, Admissible M → (nonNullOptions constructedPrior M).Finite →
      ¬ LOptimal constructedPrior chosenCosts M) := by
  obtain ⟨hint, hpos, hdens, hP1, hPu, hmean1, hmean2, hfpos⟩ := firstDensity_basic
  obtain ⟨hF1, hF2, hF3, hF4⟩ := firstDensity_conditions
  obtain ⟨hVM, hAdm, hSel, hStr, hU, hUaxis⟩ := target_menu_facts
  have hc : (0:ℝ) < 1/8 ∧ (1:ℝ)/8 < 1 := by norm_num
  have hμ : productLaw (densityLaw firstDensity) uniformLaw = constructedPrior := rfl
  have hcost : (![1, 1/8] : Fin 2 → ℝ) = chosenCosts := rfl
  have hB1 := lemma_B_1 firstDensity hdens hF1 hF2 (1/8) hc hF3 hF4
  rw [hμ] at hB1
  set L := lagrangian constructedPrior chosenCosts with hL
  -- reduction of every admissible mechanism to a structured one
  have reduce : ∀ M, Admissible M → ∃ (S : Set Option) (N : Mechanism) (d : ℝ),
      ValidMenu S ∧ Admissible N ∧ Selects S N ∧ Structured S d ∧ L M ≤ L N ∧
      ∀ a : ℝ≥0, utility N (typeAt a 0) = utility M (typeAt a 0) := by
    intro M hM
    obtain ⟨hA', hSel', hSingle', hL', -⟩ := lemma_5_2 firstDensity hdens hF1 hF2 (1/8) hc M hM
    rw [hμ, hcost] at hL'
    have hVo := selects_offered hM
    have hVS' := validMenu_project hVo.1
    obtain ⟨hA'', hSel'', hStr'', hL'', -⟩ :=
      lemma_5_4 firstLaw (1/8) hc (projectMenu (offered M)) (projected M) hVS' hA' hSel' hSingle'
    have hL''' : L (projected M) ≤ L (madeFree (projected M)) := hL''
    refine ⟨freeMenu (projectMenu (offered M)) (projected M), madeFree (projected M),
      freeProbability (projected M), validMenu_free hVS' ⟨hStr''.1, hStr''.2.1⟩, hA'', hSel'',
      hStr'', hL'.trans hL''', fun a => ?_⟩
    rw [madeFree_axis hA' a]
    exact ((lemma_5_3 (offered M) M hVo.1 hVo.2).2.2.1 a).symm
  -- positivity of L(M*)
  have hLpos : 0 < L targetMechanism := by
    obtain ⟨h1, h2, h3, h4⟩ := nullMech_facts
    have := (lemma_B_2 0 _ _ h1 h2 h3 h4).2 (by norm_num)
    rwa [lagrangian_nullMech] at this
  have hbound : ∀ M, Admissible M → L M ≤ L targetMechanism := by
    intro M hM
    obtain ⟨S, N, d, hS, hN, hSelN, hStrN, hMN, -⟩ := reduce M hM
    exact hMN.trans ((lemma_B_2 d S N hS hN hSelN hStrN).1.trans
      (ereal_mul_le hStrN.1 hStrN.2.1 hLpos.le))
  have hopt : LOptimal constructedPrior chosenCosts targetMechanism := ⟨hAdm, hbound⟩
  -- rigidity
  have rigid : ∀ M, LOptimal constructedPrior chosenCosts M →
      ∀ a : ℝ≥0, 0 < a → a < 2 → utility M (typeAt a 0) = targetUtility a := by
    intro M hM a ha0 ha2
    obtain ⟨S, N, d, hS, hN, hSelN, hStrN, hMN, hax⟩ := reduce M hM.1
    have hge : L targetMechanism ≤ L M := hM.2 _ hAdm
    have hd1 : d = 1 := by
      by_contra hne
      have hlt : d < 1 := lt_of_le_of_ne hStrN.2.1 hne
      have := (lemma_B_2 d S N hS hN hSelN hStrN).2 hlt
      exact absurd (hge.trans hMN) (not_le.2 this)
    subst hd1
    have hSO : StructuredOptimal constructedPrior (1/8) 1 S N := by
      refine ⟨hS, hN, hSelN, hStrN, fun T N' hT hN' hSel' hStr' => ?_⟩
      exact (hB1.1.2.2.2.2 T N' hT hN' hSel' hStr').trans (hge.trans hMN)
    rw [← hax]
    exact hB1.2 S N hSO a ha0 ha2
  have infinite : ∀ M, LOptimal constructedPrior chosenCosts M →
      (nonNullOptions constructedPrior M).Infinite := by
    intro M hM hfin
    have hr : ∀ x : ℝ≥0, 0 < x → x < 2 →
        utility M (typeAt x 0) = (x:ℝ) / 4 + (x:ℝ) ^ 2 / 8 := by
      intro x hx0 hx2
      rw [rigid M hM x hx0 hx2, targetUtility, if_pos]
      exact_mod_cast hx2.le
    have hmaps : Set.MapsTo (fun x : ℝ≥0 => selected M (typeAt x 0)) (Set.Ioo 0 2)
        (nonNullOptions constructedPrior M) := by
      intro x hx
      refine ⟨⟨typeAt x 0, axis_mem_priorSupport x hx.1, rfl⟩, ?_⟩
      intro hnull
      rw [Set.mem_singleton_iff] at hnull
      have h1 := utility_eq_optionUtility M (typeAt x 0)
      simp only at hnull
      rw [hnull, hr x hx.1 hx.2] at h1
      have hx0 : (0:ℝ) < x := by exact_mod_cast hx.1
      simp [optionUtility, nullOption, option] at h1
      nlinarith
    have hinf : (Set.Ioo (0:ℝ≥0) 2).Infinite := Set.Ioo_infinite (by norm_num)
    obtain ⟨x, hx, y, hy, hxy, heq⟩ := hinf.exists_ne_map_eq_of_mapsTo hmaps hfin
    try simp only at heq
    -- the common option is tangent at x and y, contradicting strict convexity at the midpoint
    set o := selected M (typeAt x 0)
    have hlin : ∀ z : ℝ≥0, optionUtility o (typeAt z 0) = o.1 0 * z - o.2 := by
      intro z; rw [optionUtility_eq]; simp
    have hx' := utility_eq_optionUtility M (typeAt x 0)
    have hy' := utility_eq_optionUtility M (typeAt y 0)
    rw [← heq] at hy'
    rw [hlin, hr x hx.1 hx.2] at hx'
    rw [hlin, hr y hy.1 hy.2] at hy'
    set m : ℝ≥0 := (x + y) / 2
    have hm0 : 0 < m := by
      have := hx.1; positivity
    have hm2 : m < 2 := by
      have h1 := hx.2; have h2 := hy.2
      simp only [m]
      rw [div_lt_iff₀ (by norm_num)]
      calc x + y < 2 + 2 := add_lt_add h1 h2
        _ = 2 * 2 := by norm_num
    have hic := ic_option hM.1 (typeAt x 0) (typeAt m 0)
    rw [hlin, hr m hm0 hm2] at hic
    have hmr : (m:ℝ) = ((x:ℝ) + y) / 2 := by simp [m]
    rw [hmr] at hic
    have hne : (x:ℝ) ≠ y := by exact_mod_cast hxy
    have hsq : 0 < ((x:ℝ) - y) ^ 2 := by positivity
    nlinarith
  refine ⟨hint, hpos, hdens, hF1, hF2, hF3, hF4, hP1, hPu, hVM, hSel, hU, hopt,
    fun M hM => ⟨fun a ha0 ha2 => ?_, infinite M hM⟩, fun M _ hfin hopt' => infinite M hopt' hfin⟩
  rw [rigid M hM a ha0 ha2, targetUtility, if_pos]
  exact_mod_cast ha2.le
