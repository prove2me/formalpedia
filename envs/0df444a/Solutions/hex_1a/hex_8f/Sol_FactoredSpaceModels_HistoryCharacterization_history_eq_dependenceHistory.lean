-- Prove2me | solution 1 for FactoredSpaceModels.HistoryCharacterization.history_eq_dependenceHistory
-- status  : ACCEPTED   (prove)
-- author  : @holgerdell
-- created : 2026-12-08T15:21:43.358946+00:00
-- url     : https://prove2.me/submissions/156945c4-71b7-4051-a0e4-3537f45cdf35

import Theorems.hex_ff.hex_c9.Thm_FactoredSpaceModels_history_isLeast
import Theorems.hex_79.hex_eb.Thm_FactoredSpaceModels_history_union_events_set
import Theorems.hex_83.hex_07.Thm_FactoredSpaceModels_soundness_events
import Theorems.hex_af.hex_19.Thm_FactoredSpaceModels_completeness_events

open Classical Finset FactoredSpaceModels

variable {I : Type*} [Fintype I] [DecidableEq I] {Ω : FactoredSpace I}
variable [∀ i, Fintype (Ω.Factor i)]

omit [∀ i, Fintype (Ω.Factor i)] in
private theorem history_generates {α : Type*} (X : Ω → α) (C : Set Ω) :
    Generates (ℋ X C) X C := (history_isLeast X C).1

omit [∀ i, Fintype (Ω.Factor i)] in
private theorem history_minimal {α : Type*} (X : Ω → α) (C : Set Ω)
    (J : Finset I) (hJ : Generates J X C) : ℋ X C ⊆ J :=
  (history_isLeast X C).2 hJ

omit [∀ i, Fintype (Ω.Factor i)] in
private lemma disintegrates_complement (J : Finset I) (C : Set Ω)
    (h : Disintegrates J C) : Disintegrates (univ \ J) C := by
  classical
  intro a b ha hb
  have heq : merge (univ \ J) a b = merge J b a := by
    ext i
    by_cases hi : i ∈ J <;> simp [merge, hi]
  rw [heq]
  exact h b a hb ha

/-- Outside the history, every event specifying a coordinate is independent
of `A` under every product distribution, given `C`. -/
private lemma coordinate_indep_of_not_mem (A C : Set Ω) (i : I)
    (hi : i ∉ ℋₑ A C) (v : Ω.Factor i) :
    UnivIndepEvents A {ω | ω i = v} C := by
  classical
  let H := ℋₑ A C
  have hgen := history_generates (fun ω => (decide (ω ∈ A) : Bool)) C
  have hB : ℋₑ {ω | ω i = v} C ⊆ univ \ H := by
    apply history_minimal
    refine ⟨disintegrates_complement H C hgen.1, ?_⟩
    intro a b _ _ hab
    have heq := hab i (by simpa [H] using hi)
    simp only [Set.mem_ofPred_eq, heq]
  apply soundness_events
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro j hj
  exact (Finset.mem_sdiff.mp (hB (Finset.mem_inter.mp hj).2)).2
    (Finset.mem_inter.mp hj).1

omit [∀ i, Fintype (Ω.Factor i)] in
/-- If all outcomes in `C` agree at `i`, no variable needs `i` in its history. -/
private lemma not_mem_of_constant_coordinate {α : Type*}
    (X : Ω → α) (C : Set Ω) (i : I)
    (h : ∀ a ∈ C, ∀ b ∈ C, a i = b i) : i ∉ ℋ X C := by
  classical
  have hgen : Generates (univ \ {i}) X C := by
    constructor
    · intro a b ha hb
      have heq : merge (univ \ {i}) a b = a := by
        ext j
        by_cases hj : j = i
        · subst j; simpa [merge] using (h a ha b hb).symm
        · simp [merge, hj]
      rwa [heq]
    · intro a b ha hb hab
      apply congrArg X
      funext j
      by_cases hj : j = i
      · subst j; exact h a ha b hb
      · exact hab j (by simp [hj])
  intro hi
  simpa using history_minimal X C _ hgen hi

omit [∀ i, Fintype (Ω.Factor i)] in
/-- A nonconstant coordinate event needs its own coordinate in its history. -/
private lemma coordinate_mem (C : Set Ω) (i : I)
    (a b : Ω) (ha : a ∈ C) (hb : b ∈ C) (hne : a i ≠ b i) :
    i ∈ ℋₑ {ω | ω i = a i} C := by
  classical
  by_contra hi
  let H := ℋₑ {ω | ω i = a i} C
  have hg := history_generates (fun ω => (decide (ω i = a i) : Bool)) C
  have hm : merge H a b ∈ C := hg.1 a b ha hb
  have heq := hg.2 a (merge H a b) ha hm
    (fun j hj => by change j ∈ H at hj; simp [merge, hj])
  change i ∉ H at hi
  have hbi : b i = a i := by
    simpa [merge, hi] using heq.symm
  exact hne hbi.symm

private theorem event_history_iff_possible_dependence
    (A C : Set Ω) (i : I) :
    i ∈ ℋₑ A C ↔ ∃ P : PMF Ω, Factorizes P ∧
      ∃ v : Ω.Factor i, ¬ CondIndepEvents P A {ω | ω i = v} C := by
  constructor
  · intro hi
    have varies : ∃ a ∈ C, ∃ b ∈ C, a i ≠ b i := by
      by_contra hn
      push Not at hn
      exact not_mem_of_constant_coordinate (fun ω => (decide (ω ∈ A) : Bool)) C i hn hi
    obtain ⟨a, ha, b, hb, hne⟩ := varies
    by_contra hn
    have hAll : ∀ P : PMF Ω, Factorizes P → CondIndepEvents P A {ω | ω i = a i} C :=
      fun P hP => not_not.mp fun hd => hn ⟨P, hP, a i, hd⟩
    have hm := Finset.mem_inter.mpr ⟨hi, coordinate_mem C i a b ha hb hne⟩
    rw [completeness_events _ _ _ hAll] at hm
    exact Finset.notMem_empty i hm
  · rintro ⟨P, hP, v, hdep⟩
    by_contra hi
    exact hdep (coordinate_indep_of_not_mem A C i hi v P hP)

omit [∀ i, Fintype (Ω.Factor i)] in
private theorem mem_history_iff_exists_event {α : Type*}
    (X : Ω → α) (C : Set Ω) (i : I) :
    i ∈ ℋ X C ↔ ∃ x, i ∈ ℋₑ {ω | X ω = x} C := by
  change i ∈ (ℋ X C : Set I) ↔ _
  rw [history_union_events_set]
  simp only [Set.mem_iUnion, Finset.mem_coe]

theorem solution {α : Type*}
    (X : Ω → α) (C : Set Ω) :
    ℋ X C = ({i : I | ∃ P : PMF Ω, Factorizes P ∧
      ¬ CondIndepGivenEvent P X (fun ω => ω i) C} : Finset I) := by
  classical
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rw [mem_history_iff_exists_event]
  simp only [event_history_iff_possible_dependence, CondIndepGivenEvent]
  constructor
  · rintro ⟨x, P, hP, v, hdep⟩
    exact ⟨P, hP, fun h => hdep (h x v)⟩
  · rintro ⟨P, hP, hdep⟩
    push Not at hdep
    obtain ⟨x, v, hdep⟩ := hdep
    exact ⟨x, P, hP, v, hdep⟩
