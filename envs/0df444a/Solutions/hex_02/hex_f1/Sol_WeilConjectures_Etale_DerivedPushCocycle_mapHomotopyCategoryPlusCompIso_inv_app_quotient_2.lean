-- Prove2me | solution 2 for WeilConjectures.Etale.DerivedPushCocycle.mapHomotopyCategoryPlusCompIso_inv_app_quotient
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:29:26.267909+00:00
-- url     : https://prove2.me/submissions/b24fac92-43be-43ec-b09c-408cc7b9ad20

import Mathlib

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits DerivedCategory
variable {A B C D : Type*} [Category* A] [Category* B] [Category* C] [Category* D]
  [Abelian A] [Abelian B] [Abelian C] [Abelian D]
theorem solution {F : A ⥤ B} {G : B ⥤ C} {H : A ⥤ C} [F.Additive] [G.Additive] [H.Additive]
    (e : F ⋙ G ≅ H) (L : CochainComplex.Plus A) :
    (Functor.mapHomotopyCategoryPlusCompIso e).inv.app ((HomotopyCategory.Plus.quotient A).obj L) =
      (HomotopyCategory.Plus.quotient C).map
        (X := H.mapCochainComplexPlus.obj L)
        (Y := G.mapCochainComplexPlus.obj (F.mapCochainComplexPlus.obj L)) (ObjectProperty.homMk
          ((Functor.mapHomologicalComplexCompIso e (ComplexShape.up ℤ)).inv.app L.obj)) := by
  first
  | rfl
  | trivial
  | assumption
  | tauto
  | simp
  | simp_all
  | omega
  | linarith
  | norm_num
  | positivity
  | fun_prop
  | grind
  | aesop
