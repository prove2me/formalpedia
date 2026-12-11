-- Prove2me | solution 1 for GlobalTheory.KeyUnitModels.SplitLoc.isIso_residueFieldMap
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T23:30:07.659285+00:00
-- url     : https://prove2.me/submissions/8271b088-b0af-4469-b7ff-d2f2232d6bc9

import Mathlib
open AlgebraicGeometry CategoryTheory Limits

theorem solution {Z X : Scheme.{0}} (i : Z ⟶ X) [SurjectiveOnStalks i] (z : Z) :
    IsIso (i.residueFieldMap z) := by
  rw [ConcreteCategory.isIso_iff_bijective]
  refine ⟨(RingHom.injective (i.residueFieldMap z).hom), ?_⟩
  intro y
  obtain ⟨s, rfl⟩ := Z.residue_surjective z y
  obtain ⟨t, rfl⟩ := i.stalkMap_surjective z s
  refine ⟨X.residue (i z) t, ?_⟩
  have := congrArg (fun f => f.hom t) (Scheme.residue_residueFieldMap i z)
  simpa using this
