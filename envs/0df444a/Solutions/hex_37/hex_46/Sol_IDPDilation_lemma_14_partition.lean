-- Prove2me | solution 1 for IDPDilation.lemma_14_partition
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T10:15:45.447429+00:00
-- url     : https://prove2.me/submissions/64ff9ae1-4edc-4a74-8b49-cd8d1bc6ca66

import Mathlib

open Finset

theorem solution {S : Type} [Fintype S] [DecidableEq S] {ℓ k r : ℕ}
    (col : S → Fin r → ℤ) (f : Fin ℓ → S) (μ : Fin k → S → ℕ)
    (hμ : ∀ z, ∑ j, μ j z = (univ.filter (fun l => f l = z)).card) :
    ∃ g : Fin ℓ → Fin k, ∀ j,
      (∀ z, (univ.filter (fun l => g l = j ∧ f l = z)).card = μ j z) ∧
      (univ.filter (fun l => g l = j)).card = ∑ z, μ j z ∧
      ∑ l ∈ univ.filter (fun l => g l = j), col (f l) = ∑ z, μ j z • col z := by
  classical
  have hcard : ∀ z, Fintype.card {l // f l = z} = Fintype.card (Σ j, Fin (μ j z)) := by
    intro z
    rw [Fintype.card_sigma, Fintype.card_subtype]
    simp [hμ z]
  let e : ∀ z, {l // f l = z} ≃ Σ j, Fin (μ j z) := fun z => Fintype.equivOfCardEq (hcard z)
  let g : Fin ℓ → Fin k := fun l => (e (f l) ⟨l, rfl⟩).1
  have hcnt : ∀ j z, (univ.filter (fun l => g l = j ∧ f l = z)).card = μ j z := by
    intro j z
    have h1 : (univ.filter (fun l => g l = j ∧ f l = z)).card =
        Fintype.card {x : {l // f l = z} // (e z x).1 = j} := by
      rw [Fintype.card_subtype]
      refine Finset.card_bij (fun l hl => ⟨l, (Finset.mem_filter.mp hl).2.2⟩) ?_ ?_ ?_
      · intro l hl
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl ⊢
        obtain ⟨hg, hf⟩ := hl
        subst hf
        exact hg
      · intro a _ b _ h
        simpa using congrArg Subtype.val h
      · intro x hx
        refine ⟨x.1, ?_, rfl⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
        obtain ⟨x, hx'⟩ := x
        subst hx'
        exact ⟨hx, rfl⟩
    rw [h1]
    have h2 : Fintype.card {x : {l // f l = z} // (e z x).1 = j} =
        Fintype.card {y : Σ j', Fin (μ j' z) // y.1 = j} :=
      Fintype.card_congr ((e z).subtypeEquiv (fun _ => Iff.rfl))
    rw [h2]
    have h3 : Fintype.card {y : Σ j', Fin (μ j' z) // y.1 = j} = Fintype.card (Fin (μ j z)) := by
      refine Fintype.card_congr
        { toFun := fun y => (by obtain ⟨⟨j', i⟩, hy⟩ := y; exact hy ▸ i)
          invFun := fun i => ⟨⟨j, i⟩, rfl⟩
          left_inv := by rintro ⟨⟨j', i⟩, hy⟩; subst hy; rfl
          right_inv := by intro i; rfl }
    rw [h3, Fintype.card_fin]
  refine ⟨g, fun j => ⟨hcnt j, ?_, ?_⟩⟩
  · rw [Finset.card_eq_sum_card_fiberwise (f := f) (t := univ) (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_congr rfl (fun z _ => ?_)
    rw [← hcnt j z, Finset.filter_filter]
  · rw [← Finset.sum_fiberwise_of_maps_to (g := f) (t := univ) (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_congr rfl (fun z _ => ?_)
    rw [Finset.filter_filter]
    have : ∀ l ∈ univ.filter (fun l => g l = j ∧ f l = z), col (f l) = col z := by
      intro l hl; rw [(Finset.mem_filter.mp hl).2.2]
    rw [Finset.sum_congr rfl this, Finset.sum_const, hcnt j z]
