-- Prove2me | solution 1 for FamilyGenTest.eq_4
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-03T20:46:09.066675+00:00
-- url     : https://prove2.me/submissions/55fa82d6-65a0-482f-bae9-a73325b44851

import Mathlib
import Definitions.hex_df.hex_65.Def_FamilyGenTest_Vstar

namespace FamilyGenTest

variable {I : Type*} [Fintype I] [DecidableEq I]

lemma mem_compatible_test (s : State I) (i : I) (hi : s i = none) (γ : Fin 3) (g : I → Fin 3) :
    g ∈ compatible (test s i γ) ↔ g ∈ compatible s ∧ g i = γ := by
  unfold compatible test
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro h
    refine ⟨fun j δ hj => ?_, h i γ (by simp)⟩
    have hji : j ≠ i := by rintro rfl; simp [hi] at hj
    exact h j δ (by rw [Function.update_of_ne hji]; exact hj)
  · rintro ⟨h, hg⟩ j δ hj
    by_cases hji : j = i
    · subst hji; simp at hj; rw [hg, hj]
    · rw [Function.update_of_ne hji] at hj; exact h j δ hj

lemma untested_test (s : State I) (i : I) (γ : Fin 3) :
    untested (test s i γ) = (untested s).erase i := by
  ext j
  by_cases hji : j = i
  · subst hji; unfold untested test; simp
  · unfold untested test; simp [hji]

lemma sum_posterior (μ : Prior I) (s : State I) (hs : Feasible μ s) :
    ∑ g, posterior μ s g = 1 := by
  unfold posterior
  rw [Finset.sum_ite_mem, Finset.univ_inter, ← Finset.sum_div]
  exact div_self (ne_of_gt hs)

lemma marginal_eq (μ : Prior I) (s : State I) (i : I) (hi : s i = none) (γ : Fin 3) :
    marginal μ s i γ = mass μ (test s i γ) / mass μ s := by
  unfold marginal mass
  rw [Finset.sum_div]
  have : compatible (test s i γ) = (compatible s).filter (fun g => g i = γ) := by
    ext g; rw [mem_compatible_test s i hi, Finset.mem_filter]
  rw [this]
  refine Finset.sum_congr rfl fun g hg => ?_
  rw [Finset.mem_filter] at hg
  simp [posterior, hg.1, mass]

lemma mass_nonneg (μ : Prior I) (s : State I) : 0 ≤ mass μ s :=
  Finset.sum_nonneg fun g _ => μ.nonneg g

lemma marginal_nonneg (μ : Prior I) (s : State I) (i : I) (γ : Fin 3) :
    0 ≤ marginal μ s i γ := by
  unfold marginal posterior
  refine Finset.sum_nonneg fun g _ => ?_
  split_ifs
  · exact div_nonneg (μ.nonneg g) (mass_nonneg μ s)
  · exact le_rfl

lemma marginal_infeasible (μ : Prior I) (s : State I) (i : I) (hi : s i = none) (γ : Fin 3)
    (h : ¬ Feasible μ (test s i γ)) : marginal μ s i γ = 0 := by
  have : mass μ (test s i γ) = 0 := le_antisymm (not_lt.mp h) (mass_nonneg _ _)
  rw [marginal_eq μ s i hi, this, zero_div]

lemma marginal_eq_sum (μ : Prior I) (s : State I) (i : I) (γ : Fin 3) :
    marginal μ s i γ = ∑ g, if g i = γ then posterior μ s g else 0 := by
  unfold marginal
  rw [← Finset.sum_filter]
  apply Finset.sum_subset
  · intro g hg; simp only [Finset.mem_filter] at hg ⊢; exact ⟨Finset.mem_univ _, hg.2⟩
  · intro g hg hg'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg hg'
    have : g ∉ compatible s := fun h => hg' ⟨h, hg⟩
    simp [posterior, this]

lemma posterior_split (μ : Prior I) (s : State I) (hs : Feasible μ s) (i : I) (hi : s i = none)
    (γ : Fin 3) (g : I → Fin 3) :
    (if g i = γ then posterior μ s g else 0) = marginal μ s i γ * posterior μ (test s i γ) g := by
  rw [marginal_eq μ s i hi]
  have hm := mem_compatible_test s i hi γ g
  unfold posterior
  by_cases hgi : g i = γ
  · by_cases hgc : g ∈ compatible s
    · have hc : g ∈ compatible (test s i γ) := hm.mpr ⟨hgc, hgi⟩
      simp only [hgi, hgc, hc, if_true]
      by_cases hM : mass μ (test s i γ) = 0
      · have : μ.prob g = 0 := by
          apply le_antisymm _ (μ.nonneg g)
          rw [← hM]; unfold mass
          exact Finset.single_le_sum (fun h _ => μ.nonneg h) hc
        simp [this, hM]
      · have := ne_of_gt hs
        field_simp
    · have hc : g ∉ compatible (test s i γ) := fun h => hgc (hm.mp h).1
      simp [hgc, hc]
  · have hc : g ∉ compatible (test s i γ) := fun h => hgi (hm.mp h).2
    simp [hgi, hc]

/-- Value of testing `i` in `s` with continuation `V`. -/
noncomputable def qval (R : Rewards I) (μ : Prior I) (V : State I → ℝ) (s : State I) (i : I) : ℝ :=
  ∑ γ, marginal μ s i γ * (testedReward R i γ - cost R μ s i + V (test s i γ))

lemma value_none (R : Rewards I) (μ : Prior I) (π : Policy I) (s : State I) (hs : Feasible μ s)
    (h : π.1 s = none) : value R μ π s = stopValue R μ s := by
  have : ∀ n g, returnFrom R μ π n s g = stopValue R μ s := by
    intro n g; cases n <;> simp [returnFrom, h]
  simp only [value, this, ← Finset.sum_mul, sum_posterior μ s hs, one_mul]

lemma value_some (R : Rewards I) (μ : Prior I) (π : Policy I) (s : State I) (hs : Feasible μ s)
    (i : I) (h : π.1 s = some i) : value R μ π s = qval R μ (value R μ π) s i := by
  have hmem := π.2 s
  rw [h] at hmem
  have hu : i ∈ untested s := by simpa [actionSet] using hmem
  have hi : s i = none := by simpa [untested] using hu
  obtain ⟨m, hm⟩ : ∃ m, (untested s).card = m + 1 :=
    ⟨_, (Nat.succ_pred_eq_of_pos (Finset.card_pos.mpr ⟨i, hu⟩)).symm⟩
  have hcard : ∀ γ, (untested (test s i γ)).card = m := by
    intro γ; rw [untested_test, Finset.card_erase_of_mem hu, hm]; rfl
  unfold value qval
  rw [hm]
  simp only [returnFrom, h]
  have step : ∀ g, posterior μ s g *
      (testedReward R i (g i) - cost R μ s i + returnFrom R μ π m (test s i (g i)) g)
      = ∑ γ, (if g i = γ then posterior μ s g else 0) *
          (testedReward R i γ - cost R μ s i + returnFrom R μ π m (test s i γ) g) := by
    intro g
    rw [Finset.sum_eq_single (g i)]
    · simp
    · intro b _ hb; simp [Ne.symm hb]
    · simp
  simp only [step]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun γ _ => ?_
  simp only [posterior_split μ s hs i hi, mul_assoc, ← Finset.mul_sum]
  have hS : marginal μ s i γ * ∑ g, posterior μ (test s i γ) g = marginal μ s i γ := by
    have := marginal_eq_sum μ s i γ
    simp only [posterior_split μ s hs i hi, ← Finset.mul_sum] at this
    exact this.symm
  rw [hcard]
  simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
  rw [← mul_assoc, hS]

lemma value_le (R : Rewards I) (μ : Prior I) (π : Policy I) (s : State I) (hs : Feasible μ s) :
    value R μ π s ≤ actionValue R μ s (π.1 s) := by
  cases h : π.1 s with
  | none => rw [value_none R μ π s hs h]; rfl
  | some i =>
    rw [value_some R μ π s hs i h]
    show _ ≤ Qstar R μ s i
    unfold qval Qstar
    gcongr with γ
    · exact marginal_nonneg μ s i γ
    · exact Finset.le_sup' (fun ρ : Policy I => value R μ ρ (test s i γ)) (Finset.mem_univ π)

lemma greedy_value (R : Rewards I) (μ : Prior I) (π : Policy I) (hg : IsGreedy R μ π) :
    ∀ n (s : State I), (untested s).card = n → Feasible μ s →
      value R μ π s = Vstar R μ s ∧
      Vstar R μ s = (actionSet s).sup' (Finset.insert_nonempty _ _) (actionValue R μ s) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro s hn hs
  have hA : value R μ π s = actionValue R μ s (π.1 s) := by
    cases h : π.1 s with
    | none => rw [value_none R μ π s hs h]; rfl
    | some i =>
      rw [value_some R μ π s hs i h]
      show _ = Qstar R μ s i
      have hmem := π.2 s
      rw [h] at hmem
      have hu : i ∈ untested s := by simpa [actionSet] using hmem
      have hi : s i = none := by simpa [untested] using hu
      unfold qval Qstar
      refine Finset.sum_congr rfl fun γ _ => ?_
      by_cases hf : Feasible μ (test s i γ)
      · have hlt : (untested (test s i γ)).card < n := by
          rw [untested_test, ← hn]; exact Finset.card_erase_lt_of_mem hu
        rw [(ih _ hlt _ rfl hf).1]
      · rw [marginal_infeasible μ s i hi γ hf, zero_mul, zero_mul]
  have hsup : actionValue R μ s (π.1 s)
      = (actionSet s).sup' (Finset.insert_nonempty _ _) (actionValue R μ s) :=
    le_antisymm (Finset.le_sup' _ (π.2 s)) (Finset.sup'_le _ _ fun a ha => hg s hs a ha)
  have h1 : value R μ π s ≤ Vstar R μ s :=
    Finset.le_sup' (fun ρ : Policy I => value R μ ρ s) (Finset.mem_univ π)
  have h2 : Vstar R μ s ≤ (actionSet s).sup' (Finset.insert_nonempty _ _) (actionValue R μ s) :=
    Finset.sup'_le _ _ fun ρ _ => (value_le R μ ρ s hs).trans (Finset.le_sup' _ (ρ.2 s))
  constructor <;> linarith

lemma exists_greedy (R : Rewards I) (μ : Prior I) : ∃ π : Policy I, IsGreedy R μ π := by
  have h : ∀ s : State I, ∃ a ∈ actionSet s, ∀ b ∈ actionSet s,
      actionValue R μ s b ≤ actionValue R μ s a := fun s =>
    Finset.exists_max_image (actionSet s) (actionValue R μ s) (Finset.insert_nonempty _ _)
  exact ⟨⟨fun s => (h s).choose, fun s => (h s).choose_spec.1⟩,
    fun s _ a ha => (h s).choose_spec.2 a ha⟩

end FamilyGenTest

open FamilyGenTest in
theorem solution {I : Type*} [Fintype I] [DecidableEq I] (R : Rewards I) (μ : Prior I) :
    (∀ s, Feasible μ s →
      Vstar R μ s = (actionSet s).sup' (Finset.insert_nonempty _ _) (actionValue R μ s)) ∧
    (∃ π : Policy I, IsOptimal R μ π) ∧
    ∀ π : Policy I, IsOptimal R μ π ↔ IsGreedy R μ π := by
  obtain ⟨π0, hπ0⟩ := exists_greedy R μ
  have key := fun π hg s hs => greedy_value R μ π hg _ s rfl hs
  refine ⟨fun s hs => (key π0 hπ0 s hs).2, ⟨π0, fun s hs => (key π0 hπ0 s hs).1⟩,
    fun π => ⟨fun ho s hs a ha => ?_, fun hg s hs => (key π hg s hs).1⟩⟩
  calc actionValue R μ s a
      ≤ (actionSet s).sup' (Finset.insert_nonempty _ _) (actionValue R μ s) :=
        Finset.le_sup' _ ha
    _ = Vstar R μ s := (key π0 hπ0 s hs).2.symm
    _ = value R μ π s := (ho s hs).symm
    _ ≤ actionValue R μ s (π.1 s) := value_le R μ π s hs
