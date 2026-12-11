-- Prove2me | solution 1 for WeightedUnionClosed.cloned_family_union_closed
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T13:41:32.005575+00:00
-- url     : https://prove2.me/submissions/b4c7b001-c0a8-4b7c-970e-34b93ade9983

import Definitions.hex_73.hex_32.Def_WeightedUnionClosedCore_9CASZE

open WeightedUnionClosed

theorem solution {U : Type} (M : Nat) (A : (U → Bool) → Prop)
    (hA : IsUnionClosed (subsetSemilattice U) A) :
    IsUnionClosed (subsetSemilattice (U × Fin M)) (ClonedFamily M A) := by
  intro S T hS hT
  obtain ⟨b1, hb1, e1⟩ := hS
  obtain ⟨b2, hb2, e2⟩ := hT
  refine ⟨bUnion b1 b2, hA b1 b2 hb1 hb2, ?_⟩
  intro u i
  show bUnion S T (u, i) = bUnion b1 b2 u
  simp only [bUnion, e1, e2]
