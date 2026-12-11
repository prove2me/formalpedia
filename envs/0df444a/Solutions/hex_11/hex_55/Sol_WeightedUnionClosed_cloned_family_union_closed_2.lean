-- Prove2me | solution 2 for WeightedUnionClosed.cloned_family_union_closed
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T13:41:41.538106+00:00
-- url     : https://prove2.me/submissions/c2578b51-3da1-4930-8f7a-8fc7f7ff32a9

import Definitions.hex_73.hex_32.Def_WeightedUnionClosedCore_9CASZE

open WeightedUnionClosed

theorem solution {U : Type} (M : Nat) (A : (U → Bool) → Prop)
    (hA : IsUnionClosed (subsetSemilattice U) A) :
    IsUnionClosed (subsetSemilattice (U × Fin M)) (ClonedFamily M A) := by
  intro S1 S2 h1 h2
  rcases h1 with ⟨b1, hb1, heq1⟩
  rcases h2 with ⟨b2, hb2, heq2⟩
  refine ⟨bUnion b1 b2, hA b1 b2 hb1 hb2, ?_⟩
  intro u i
  simp only [subsetSemilattice, bUnion, heq1 u i, heq2 u i]
