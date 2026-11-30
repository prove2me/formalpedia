-- Prove2me | solution 1 for FoundationsML.ModelSelection.measurable_functions_not_countable_union_finite_vc
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T18:12:19.502362+00:00
-- url     : https://prove2.me/submissions/2bec7f0f-b337-4533-99fe-afb0ee01c395

import Mathlib

theorem solution {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X] [Infinite X]
    (H : ℕ → Set (X → ℝ))
    (hfin : ∀ k, ∃ d : ℕ, ∀ A : Finset X, d < A.card →
      ∃ B ⊆ A, ∀ h ∈ H k, ∃ x ∈ A, ¬ (h x = 1 ↔ x ∈ B)) :
    ∃ f : X → ℝ, Measurable f ∧ (∀ x, f x = 1 ∨ f x = -1) ∧ ∀ k, f ∉ H k := by
  classical
  choose d hd using hfin
  let e : ℕ ↪ X := Infinite.natEmbedding X
  have hinj : ∀ k, Function.Injective (fun i : ℕ => e (Nat.pair k i)) := by
    intro k i j hij
    have h1 := e.injective hij
    have h2 := congrArg Nat.unpair h1
    simp only [Nat.unpair_pair, Prod.mk.injEq] at h2
    exact h2.2
  let A : ℕ → Finset X := fun k => (Finset.range (d k + 1)).map ⟨fun i => e (Nat.pair k i), hinj k⟩
  have hA : ∀ k, d k < (A k).card := by intro k; simp [A]
  have hdisj : ∀ j k x, x ∈ A j → x ∈ A k → j = k := by
    intro j k x hj hk
    simp only [A, Finset.mem_map, Finset.mem_range, Function.Embedding.coeFn_mk] at hj hk
    obtain ⟨i, -, rfl⟩ := hj
    obtain ⟨i', -, hi'⟩ := hk
    have h1 := e.injective hi'
    have h2 := congrArg Nat.unpair h1
    simp only [Nat.unpair_pair, Prod.mk.injEq] at h2
    exact h2.1.symm
  choose B hBsub hB using fun k => hd k (A k) (hA k)
  let C : Set X := ⋃ k, (B k : Set X)
  have hC : C.Countable := Set.countable_iUnion (fun k => (B k).countable_toSet)
  have hCm : MeasurableSet C := hC.measurableSet
  refine ⟨fun x => if x ∈ C then 1 else -1, ?_, ?_, ?_⟩
  · exact Measurable.ite hCm measurable_const measurable_const
  · intro x
    by_cases hx : x ∈ C <;> simp [hx]
  · intro k hk
    obtain ⟨x, hxA, hx⟩ := hB k _ hk
    apply hx
    have key : x ∈ C ↔ x ∈ B k := by
      constructor
      · intro hxC
        obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hxC
        have hjk : j = k := hdisj j k x (hBsub j hj) hxA
        subst hjk
        exact hj
      · intro hxB
        exact Set.mem_iUnion.mpr ⟨k, hxB⟩
    by_cases hxC : x ∈ C
    · simp [hxC, key.mp hxC]
    · have : x ∉ B k := fun h => hxC (key.mpr h)
      simp [hxC, this]
      norm_num
