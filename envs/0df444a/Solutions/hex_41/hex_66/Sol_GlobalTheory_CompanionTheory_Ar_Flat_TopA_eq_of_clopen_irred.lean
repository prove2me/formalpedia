-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Flat.TopA.eq_of_clopen_irred
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T11:27:51.99507+00:00
-- url     : https://prove2.me/submissions/a37d28b9-2bab-4bdf-ae65-aefdfe3bf4de

import Mathlib
theorem solution {X : Type*} [TopologicalSpace X] {U U' : Set X} (hU : IsClopen U)
    (hUi : IsIrreducible U) (hU' : IsClopen U') (hUi' : IsIrreducible U') {u : X} (hu : u ∈ U) (hu' : u ∈ U') :
    U = U' := by
  have key : ∀ {A B : Set X}, IsClopen A → IsIrreducible A → IsClopen B → u ∈ A → u ∈ B → A ⊆ B := by
    intro A B hA hAi hB huA huB
    by_contra hne
    obtain ⟨x, hxA, hxB⟩ := Set.not_subset.1 hne
    have h1 := hAi.2
    have := hAi.isPreirreducible
    obtain ⟨z, hzA, hzB⟩ := this B Bᶜ hB.isOpen hB.compl.isOpen ⟨u, huA, huB⟩ ⟨x, hxA, hxB⟩
    exact hzB.2 hzB.1 |>.elim
  exact Set.Subset.antisymm (key hU hUi hU' hu hu') (key hU' hUi' hU hu' hu)
