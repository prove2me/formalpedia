-- Prove2me | solution 2 for WeilConjectures.Etale.pbAux2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:26:56.692406+00:00
-- url     : https://prove2.me/submissions/767edc66-31ab-4915-b526-7e17d72fffa2

import Mathlib

set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits Opposite Abelian AlgebraicGeometry
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
universe u
theorem solution {X Y T : Scheme.{u}} (f : X ⟶ Y) (π : T ⟶ X) (l : T ⟶ pullback f (π ≫ f)) :
    l ≫ (pullbackLeftPullbackSndIso f f π).inv ≫ pullback.fst (pullback.snd f f) π ≫
      pullback.snd f f = l ≫ pullback.snd f (π ≫ f) ≫ π := by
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
