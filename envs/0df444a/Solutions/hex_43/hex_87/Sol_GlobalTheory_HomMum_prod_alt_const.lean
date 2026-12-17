-- Prove2me | solution 1 for GlobalTheory.HomMum.prod_alt_const
-- status  : ACCEPTED   (prove)
-- author  : @soRaX-dot-curiou5
-- created : 2026-12-14T05:33:14.223475+00:00
-- url     : https://prove2.me/submissions/48a9af97-e0c8-4609-9ce9-157549c83142

import Mathlib
set_option maxHeartbeats 400000

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open scoped CategoryTheory.Obj
noncomputable section
variable {S : Scheme.{0}}

theorem solution {U : Type} [CommGroup U] (m : U) :
    ∏ I : ULift.{0} (Finset (Fin 2)), m ^ ((-1 : ℤ) ^ (2 - I.down.card)) = 1 := by
  rw [← Equiv.prod_comp Equiv.ulift.symm]
  have : (Finset.univ : Finset (Finset (Fin 2))) = {∅, {0}, {1}, {0,1}} := by decide
  simp only [this]
  rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]
  simp

