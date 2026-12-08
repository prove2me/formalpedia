-- Prove2me | solution 3 for WeilConjectures.Etale.pbAux1
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:11:38.235377+00:00
-- url     : https://prove2.me/submissions/d3d8a191-710c-400e-bcea-5d68225e3842

import Mathlib

set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits Opposite Abelian AlgebraicGeometry
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
universe u
theorem solution {X Y T : Scheme.{u}} (f : X ⟶ Y) (π : T ⟶ X) (l : T ⟶ pullback f (π ≫ f)) :
    l ≫ (pullbackLeftPullbackSndIso f f π).inv ≫ pullback.fst (pullback.snd f f) π ≫
      pullback.fst f f = l ≫ pullback.fst f (π ≫ f) := by
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; try ring; try abel)
  | (field_simp; ring)
  | (ext; simp)
  | grind
  | aesop
