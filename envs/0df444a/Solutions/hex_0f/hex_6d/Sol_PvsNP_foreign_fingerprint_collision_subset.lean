-- Prove2me | solution 1 for PvsNP.foreign_fingerprint_collision_subset
-- status  : ACCEPTED   (prove)
-- author  : @Jie Luo
-- created : 2026-11-27T21:00:46.546418+00:00
-- url     : https://prove2.me/submissions/ed9b7ed1-5400-415f-b9cb-be2f1ce7638a

import Mathlib

set_option autoImplicit false

theorem solution {Row Block Fingerprint : Type*}
    [DecidableEq Row]
    (reference patched other : Row → Block) (fingerprint : Row → Block → Fingerprint)
    (pool edited : Finset Row) (b k : ℕ)
    (poolSize : b + k ≤ pool.card) (editSize : edited.card ≤ b)
    (different : ∀ i ∈ pool, reference i ≠ other i)
    (unchanged : ∀ i, i ∉ edited → patched i = reference i)
    (accepts : ∀ i, fingerprint i (patched i) = fingerprint i (other i)) :
    ∃ selected : Finset Row, selected ⊆ pool ∧ selected.card = k ∧
      ∀ i ∈ selected, reference i ≠ other i ∧
        fingerprint i (reference i) = fingerprint i (other i) := by
  have enough : k ≤ (pool \ edited).card := by
    have split := Finset.card_le_card_sdiff_add_card (s := pool) (t := edited)
    omega
  obtain ⟨selected, inside, size⟩ := Finset.exists_subset_card_eq enough
  refine ⟨selected, fun i hi => (Finset.mem_sdiff.mp (inside hi)).1, size, ?_⟩
  intro i hi
  obtain ⟨wi, ni⟩ := Finset.mem_sdiff.mp (inside hi)
  exact ⟨different i wi, (congrArg (fingerprint i) (unchanged i ni)).symm.trans (accepts i)⟩

#print axioms solution
