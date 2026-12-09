-- Prove2me | solution 1 for Renaud2019.Parisian.Bridges.orderedTimesMeasurable
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T00:16:57.662811+00:00
-- url     : https://prove2.me/submissions/e22fd062-54e9-473c-9ef4-cd6d52e621e6

import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Set.Finite.Lattice

open MeasureTheory Set
open scoped NNReal

theorem solution {Ξ : Type*} [MeasurableSpace Ξ]
    (X T : ℕ → Ξ → ℝ≥0) (A : ℕ → Set Ξ)
    (hX : ∀ i, Measurable (X i)) (hA : ∀ i, MeasurableSet (A i))
    (hT : ∀ η, StrictMono (fun n => T n η))
    (hR : ∀ η, range (fun n => T n η) = {s | ∃ i, η ∈ A i ∧ X i η = s}) :
    ∀ n, Measurable (T n) := by
  classical
  intro n
  apply measurable_of_Iio
  intro t
  let G (f : Fin (n+1) → ℕ) : Set Ξ :=
    {η | (∀ j, η ∈ A (f j) ∧ X (f j) η < t) ∧
      Function.Injective (fun j => X (f j) η)}
  have hG (f : Fin (n+1) → ℕ) : MeasurableSet (G f) := by
    refine MeasurableSet.inter ?_ ?_
    · change MeasurableSet {η : Ξ | ∀ j, η ∈ A (f j) ∧ X (f j) η < t}
      have he : {η : Ξ | ∀ j, η ∈ A (f j) ∧ X (f j) η < t} =
          ⋂ j, A (f j) ∩ {η | X (f j) η < t} := by ext η; simp
      rw [he]
      exact MeasurableSet.iInter (fun j =>
        (hA (f j)).inter (measurableSet_lt (hX (f j)) measurable_const))
    · have hset : {η | Function.Injective (fun j => X (f j) η)} =
          ⋂ j, ⋂ i, if j = i then univ else {η | X (f j) η ≠ X (f i) η} := by
        ext η
        simp only [mem_setOf_eq, mem_iInter, Function.Injective]
        constructor
        · intro h j i
          by_cases hji : j = i
          · simp [hji]
          · simp only [if_neg hji, mem_setOf_eq]
            exact fun he => hji (h he)
        · intro h j i he
          by_contra hji
          have hh := h j i
          simp [hji, he] at hh
      change MeasurableSet {η : Ξ | Function.Injective (fun j => X (f j) η)}
      rw [hset]
      exact MeasurableSet.iInter (fun j => MeasurableSet.iInter (fun i => by
        split
        · exact MeasurableSet.univ
        · exact (measurableSet_eq_fun (hX (f j)) (hX (f i))).compl))
  have hset : T n ⁻¹' Iio t = ⋃ f, G f := by
    ext η
    change T n η < t ↔ η ∈ ⋃ f, G f
    rw [mem_iUnion]
    constructor
    · intro h
      have hh (j : Fin (n+1)) : ∃ i, η ∈ A i ∧ X i η = T j.val η := by
        change T j.val η ∈ {s | ∃ i, η ∈ A i ∧ X i η = s}
        rw [← hR η]
        exact mem_range_self _
      choose f hf using hh
      refine ⟨f, fun j => ⟨(hf j).1, ?_⟩, ?_⟩
      · rw [(hf j).2]
        exact ((hT η).monotone (Nat.le_of_lt_succ j.isLt)).trans_lt h
      · intro i j hEq
        change X (f i) η = X (f j) η at hEq
        have hEq' : T i.val η = T j.val η := by rw [← (hf i).2, ← (hf j).2, hEq]
        exact Fin.ext ((hT η).injective hEq')
    · rintro ⟨f, hf, hfInj⟩
      by_contra h
      have hh (j : Fin (n+1)) : ∃ m, T m η = X (f j) η := by
        change X (f j) η ∈ range (fun n => T n η)
        rw [hR]
        exact ⟨f j, (hf j).1, rfl⟩
      choose m hm using hh
      have hmn (j : Fin (n+1)) : m j < n := by
        by_contra hh
        have hge : t ≤ T n η := le_of_not_gt h
        have hle := hge.trans ((hT η).monotone (le_of_not_gt hh))
        rw [hm j] at hle
        exact (not_le_of_gt (hf j).2) hle
      let g (j : Fin (n+1)) : Fin n := ⟨m j, hmn j⟩
      have hi : Function.Injective g := by
        intro j i he
        apply hfInj
        change X (f j) η = X (f i) η
        rw [← hm j, ← hm i, show m j = m i from congrArg Fin.val he]
      have hcard := Fintype.card_le_of_injective g hi
      simp only [Fintype.card_fin] at hcard
      omega
  rw [hset]
  exact MeasurableSet.iUnion hG
