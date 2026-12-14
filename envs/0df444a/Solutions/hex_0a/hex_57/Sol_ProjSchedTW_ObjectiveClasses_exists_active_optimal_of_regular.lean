-- Prove2me | solution 1 for ProjSchedTW.ObjectiveClasses.exists_active_optimal_of_regular
-- status  : ACCEPTED   (prove)
-- author  : @quietlantern-001
-- created : 2026-12-13T22:59:05.279564+00:00
-- url     : https://prove2.me/submissions/f3cedb6f-8401-4bf6-a6aa-4e3cb5bd653d

import Mathlib
import Definitions.hex_c7.hex_c8.Def_ProjSchedTW_ObjectiveClasses_Project
import Definitions.hex_34.hex_f6.Def_ProjSchedTW_ObjectiveClasses_Classes
set_option autoImplicit false
namespace ProjSchedTW.ObjectiveClasses

lemma walk_bound {n : ℕ} {K : Type} (P : Project n K) {S : Fin (n + 2) → ℝ}
    (hS : S ∈ timeFeasibleSet P) {i j : Fin (n + 2)} {w : ℤ}
    (h : NetworkWalk P.E P.δ i j w) : (w : ℝ) ≤ S j - S i := by
  induction h with
  | refl => simp
  | step hw hm ih =>
    rename_i j l w
    have := hS.2.2 (j, l) hm
    push_cast
    simp only at this
    linarith

lemma poly_bdd {n : ℕ} {K : Type} (P : Project n K) {S : Fin (n + 2) → ℝ}
    (hT : S ∈ timeFeasibleSet P) (i : Fin (n + 2)) :
    S i ≤ (P.dbar : ℝ) := by
  obtain ⟨w, hw, hwalk⟩ := P.path_to_last i
  have h1 := walk_bound P hT hwalk
  have h2 := hT.2.2 _ P.back_arc
  simp only [P.back_weight, hT.1] at h2
  have h3 : ((P.p i : ℤ) : ℝ) ≤ (w : ℝ) := by exact_mod_cast hw
  have h4 : (0 : ℝ) ≤ (P.p i : ℝ) := Nat.cast_nonneg _
  push_cast at h2 h3
  linarith

lemma poly_closed {n : ℕ} {K : Type} (P : Project n K) (O : Set (Fin (n + 2) × Fin (n + 2))) :
    IsClosed (orderPolytope P O) := by
  have : orderPolytope P O = {S | S 0 = 0} ∩ (⋂ i, {S | 0 ≤ S i}) ∩
      (⋂ e ∈ P.E, {S : Fin (n + 2) → ℝ | (P.δ e.1 e.2 : ℝ) ≤ S e.2 - S e.1}) ∩
      (⋂ e ∈ O, {S : Fin (n + 2) → ℝ | S e.1 + (P.p e.1 : ℝ) ≤ S e.2}) := by
    ext S
    simp only [orderPolytope, timeFeasibleSet, Set.mem_setOf_eq, Set.mem_inter_iff,
      Set.mem_iInter]
    tauto
  rw [this]
  refine (((isClosed_eq (continuous_apply 0) continuous_const).inter
    (isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i))).inter
    (isClosed_biInter fun e _ => isClosed_le continuous_const
      ((continuous_apply _).sub (continuous_apply _)))).inter
    (isClosed_biInter fun e _ => isClosed_le
      ((continuous_apply _).add continuous_const) (continuous_apply _))

lemma poly_inf {n : ℕ} {K : Type} (P : Project n K) (O : Set (Fin (n + 2) × Fin (n + 2)))
    {S S' : Fin (n + 2) → ℝ} (h : S ∈ orderPolytope P O) (h' : S' ∈ orderPolytope P O) :
    S ⊓ S' ∈ orderPolytope P O := by
  obtain ⟨⟨a0, a1, a2⟩, a3⟩ := h
  obtain ⟨⟨b0, b1, b2⟩, b3⟩ := h'
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · simp [a0, b0]
  · intro i; simp [a1 i, b1 i]
  · intro e he
    have c1 := a2 e he
    have c2 := b2 e he
    simp only [Pi.inf_apply]
    rcases le_total (S e.1) (S' e.1) with h | h <;> rcases le_total (S e.2) (S' e.2) with h' | h'
    · rw [min_eq_left h, min_eq_left h']; exact c1
    · rw [min_eq_left h, min_eq_right h']; linarith
    · rw [min_eq_right h, min_eq_left h']; linarith
    · rw [min_eq_right h, min_eq_right h']; exact c2
  · intro e he
    have c1 := a3 e he
    have c2 := b3 e he
    simp only [Pi.inf_apply]
    rcases le_total (S e.1) (S' e.1) with h | h
    · rw [min_eq_left h]; exact le_min c1 (by linarith)
    · rw [min_eq_right h]; exact le_min (by linarith) c2

lemma poly_least {n : ℕ} {K : Type} (P : Project n K) (O : Set (Fin (n + 2) × Fin (n + 2)))
    (hne : (orderPolytope P O).Nonempty) : ∃ L, IsLeast (orderPolytope P O) L := by
  have hcomp : IsCompact (orderPolytope P O) := by
    refine Metric.isCompact_of_isClosed_isBounded (poly_closed P O) ?_
    refine (Metric.isBounded_Icc (0 : Fin (n + 2) → ℝ) (fun _ => (P.dbar : ℝ))).subset ?_
    intro S hS
    exact ⟨fun i => hS.1.2.1 i, fun i => poly_bdd P hS.1 i⟩
  obtain ⟨M, hM, hMmin⟩ := hcomp.exists_isMinOn hne
    (continuous_finsetSum Finset.univ (fun i _ => continuous_apply i)).continuousOn
  refine ⟨M, hM, fun S hS => ?_⟩
  have h1 := hMmin (poly_inf P O hM hS)
  have h3 : ∑ i, (M ⊓ S) i ≤ ∑ i, M i := Finset.sum_le_sum fun i _ => by simp
  have h4 : ∑ i, M i ≤ ∑ i, (M ⊓ S) i := by simpa using h1
  intro i
  by_contra hlt
  push Not at hlt
  have : ∑ i, (M ⊓ S) i < ∑ i, M i :=
    Finset.sum_lt_sum (fun j _ => by simp) ⟨i, Finset.mem_univ _, by simp [hlt.le, hlt]⟩
  linarith

lemma poly_feasible {n : ℕ} {K : Type} (P : Project n K) {S : Fin (n + 2) → ℝ}
    (hS : S ∈ feasibleSet P) : orderPolytope P (scheduleOrder P S) ⊆ feasibleSet P := by
  intro S' hS'
  refine ⟨hS'.1, hS'.1.1, hS'.1.2.1, fun k t ht => ?_⟩
  classical
  by_cases hA : (activeSet P S' t).Nonempty
  · obtain ⟨m, hm, hmax⟩ := Finset.exists_max_image (activeSet P S' t) S hA
    have hsub : activeSet P S' t ⊆ activeSet P S (S m) := by
      intro i hi
      have hi' := hi
      simp only [activeSet, Finset.mem_filter, Finset.mem_univ, true_and] at hi' hm ⊢
      refine ⟨hmax i hi, ?_⟩
      by_cases him : i = m
      · subst him; exact lt_add_of_pos_right _ (by
          have := lt_of_le_of_lt hi'.1 hi'.2
          have hp : (0 : ℝ) < P.p i := by linarith
          exact hp)
      · by_contra hnot
        push Not at hnot
        have hord : (i, m) ∈ scheduleOrder P S := by
          refine ⟨him, ?_⟩
          simpa using hnot
        have := hS'.2 _ hord
        simp only at this
        linarith [hm.1, hm.2, hi'.1, hi'.2]
    have h0 : 0 ≤ S m := hS.1.2.1 m
    calc usage P S' k t = ∑ i ∈ activeSet P S' t, P.r i k := rfl
      _ ≤ ∑ i ∈ activeSet P S (S m), P.r i k :=
          Finset.sum_le_sum_of_subset hsub
      _ ≤ P.R k := hS.2.2.2 k _ h0
  · rw [Finset.not_nonempty_iff_eq_empty] at hA
    simp [usage, hA]

theorem main {n : ℕ} {K : Type} (P : Project n K)
    (f : (Fin (n + 2) → ℝ) → ℝ) (hf : IsRegular f) (hS : (feasibleSet P).Nonempty) :
    ∃ S : Fin (n + 2) → ℝ, IsActive P S ∧ IsOptimal P f S := by
  classical
  let T : Set (Fin (n + 2) → ℝ) :=
    {L | L ∈ feasibleSet P ∧ ∃ O, IsLeast (orderPolytope P O) L}
  have hTfin : T.Finite := by
    let g : Set (Fin (n + 2) × Fin (n + 2)) → (Fin (n + 2) → ℝ) := fun O =>
      if h : ∃ L, IsLeast (orderPolytope P O) L then h.choose else 0
    refine (Set.finite_range g).subset ?_
    rintro L ⟨_, O, hO⟩
    refine ⟨O, ?_⟩
    have h : ∃ L, IsLeast (orderPolytope P O) L := ⟨L, hO⟩
    simp only [g, dif_pos h]
    exact (h.choose_spec.unique hO)
  have hdom : ∀ S ∈ feasibleSet P, ∃ L ∈ T, L ≤ S := by
    intro S hSf
    have hmem : S ∈ orderPolytope P (scheduleOrder P S) := ⟨hSf.1, fun e he => he.2⟩
    obtain ⟨L, hL⟩ := poly_least P _ ⟨S, hmem⟩
    exact ⟨L, ⟨poly_feasible P hSf hL.1, _, hL⟩, hL.2 hmem⟩
  have hreg : ∀ A B : Fin (n + 2) → ℝ, A ∈ feasibleSet P → B ∈ feasibleSet P → A ≤ B →
      f A ≤ f B := fun A B hA hB hAB => hf A hA.1.2.1 B hB.1.2.1 hAB
  obtain ⟨S₀', hS'⟩ := hS
  obtain ⟨L₀, hL₀, _⟩ := hdom S₀' hS'
  obtain ⟨S₀, hS₀, hS₀min'⟩ := Set.exists_min_image T f hTfin ⟨L₀, hL₀⟩
  have hfin2 : (T ∩ {L | L ≤ S₀}).Finite := hTfin.subset Set.inter_subset_left
  obtain ⟨S₁, ⟨hS₁T, hS₁le⟩, hS₁min⟩ := Set.exists_min_image (T ∩ {L | L ≤ S₀})
    (fun L => ∑ i, L i) hfin2 ⟨S₀, hS₀, (le_refl S₀ : S₀ ≤ S₀)⟩
  have hS₁le' : S₁ ≤ S₀ := hS₁le
  refine ⟨S₁, ⟨hS₁T.1, ?_⟩, hS₁T.1, fun S' hS'f => ?_⟩
  · rintro ⟨S'', ⟨_, hS''f, hne⟩, hle, _⟩
    obtain ⟨L, hLT, hLle⟩ := hdom S'' hS''f
    have hL1 : L ≤ S₁ := hLle.trans hle
    have hmin := hS₁min L ⟨hLT, hL1.trans hS₁le'⟩
    have hlt : ∑ i, S'' i < ∑ i, S₁ i := by
      obtain ⟨j, hj⟩ := Function.ne_iff.mp hne
      exact Finset.sum_lt_sum (fun j _ => hle j) ⟨j, Finset.mem_univ _, lt_of_le_of_ne (hle j) hj⟩
    have : ∑ i, L i ≤ ∑ i, S'' i := Finset.sum_le_sum fun i _ => hLle i
    linarith
  · obtain ⟨L, hLT, hLle⟩ := hdom S' hS'f
    calc f S₁ ≤ f S₀ := hreg _ _ hS₁T.1 hS₀.1 hS₁le'
      _ ≤ f L := hS₀min' L hLT
      _ ≤ f S' := hreg _ _ hLT.1 hS'f hLle

end ProjSchedTW.ObjectiveClasses

theorem solution {n : ℕ} {K : Type} (P : ProjSchedTW.ObjectiveClasses.Project n K)
    (f : (Fin (n + 2) → ℝ) → ℝ) (hf : ProjSchedTW.ObjectiveClasses.IsRegular f)
    (hS : (ProjSchedTW.ObjectiveClasses.feasibleSet P).Nonempty) :
    ∃ S : Fin (n + 2) → ℝ, ProjSchedTW.ObjectiveClasses.IsActive P S ∧
      ProjSchedTW.ObjectiveClasses.IsOptimal P f S :=
  ProjSchedTW.ObjectiveClasses.main P f hf hS
