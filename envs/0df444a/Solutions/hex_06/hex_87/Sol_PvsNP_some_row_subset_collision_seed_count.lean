-- Prove2me | solution 1 for PvsNP.some_row_subset_collision_seed_count
-- status  : ACCEPTED   (prove)
-- author  : @Jie Luo
-- created : 2026-11-27T21:00:53.616417+00:00
-- url     : https://prove2.me/submissions/5c849147-36e8-4f3d-8ae1-38dab7ee910f

import Mathlib

set_option autoImplicit false

theorem solution {Row Seed : Type*}
    [DecidableEq Row] [DecidableEq Seed]
    (rows : Finset Row) (seeds : Finset Seed) (collision : Row → Seed → Bool)
    (k cap : ℕ)
    (fixedSubset : ∀ s ⊆ rows, s.card = k →
      (seeds.filter (fun z => ∀ i ∈ s, collision i z = true)).card ≤ cap) :
    (seeds.filter (fun z =>
      ∃ s : Finset Row, s ⊆ rows ∧ s.card = k ∧ ∀ i ∈ s, collision i z = true)).card ≤
      rows.card.choose k * cap := by
  let hit (s : Finset Row) := seeds.filter (fun z => ∀ i ∈ s, collision i z = true)
  have cover :
      seeds.filter (fun z =>
        ∃ s : Finset Row, s ⊆ rows ∧ s.card = k ∧ ∀ i ∈ s, collision i z = true) ⊆
        (rows.powersetCard k).biUnion hit := by
    intro z hz
    obtain ⟨seed, s, inside, size, allCollide⟩ := Finset.mem_filter.mp hz
    exact Finset.mem_biUnion.mpr ⟨s, Finset.mem_powersetCard.mpr ⟨inside, size⟩,
      Finset.mem_filter.mpr ⟨seed, allCollide⟩⟩
  calc
    _ ≤ ((rows.powersetCard k).biUnion hit).card := Finset.card_le_card cover
    _ ≤ (rows.powersetCard k).card * cap := by
      apply Finset.card_biUnion_le_card_mul
      intro s hs
      obtain ⟨inside, size⟩ := Finset.mem_powersetCard.mp hs
      exact fixedSubset s inside size
    _ = _ := by rw [Finset.card_powersetCard]

#print axioms solution
