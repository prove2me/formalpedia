-- Prove2me | solution 2 for WeilConjectures.Etale.pbAux1
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T23:27:54.057152+00:00
-- url     : https://prove2.me/submissions/20647f2e-cc0e-4d1a-be4b-388531df0859

import Mathlib

set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits Opposite Abelian AlgebraicGeometry
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
universe u
theorem solution {X Y T : Scheme.{u}} (f : X ⟶ Y) (π : T ⟶ X) (l : T ⟶ pullback f (π ≫ f)) :
    l ≫ (pullbackLeftPullbackSndIso f f π).inv ≫ pullback.fst (pullback.snd f f) π ≫
      pullback.fst f f = l ≫ pullback.fst f (π ≫ f) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
