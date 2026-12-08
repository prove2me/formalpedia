-- Prove2me | solution 2 for WeilConjectures.Homological.mateEquiv_symm_app
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:12:56.808561+00:00
-- url     : https://prove2.me/submissions/e769bc8b-e56c-48b2-a5a3-a139728ad4a9

import Mathlib

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits DerivedCategory
open AlgebraicGeometry
variable {C D E F : Type*} [Category* C] [Category* D] [Category* E] [Category* F]
  {G : C ⥤ E} {H : D ⥤ F} {L₁ : C ⥤ D} {R₁ : D ⥤ C} {L₂ : E ⥤ F} {R₂ : F ⥤ E}
  (adj₁ : L₁ ⊣ R₁) (adj₂ : L₂ ⊣ R₂)
theorem solution (β : R₁ ⋙ G ⟶ H ⋙ R₂) (c : C) :
    ((mateEquiv adj₁ adj₂).symm β).app c =
      L₂.map (G.map (adj₁.unit.app c)) ≫ L₂.map (β.app (L₁.obj c)) ≫
        adj₂.counit.app (H.obj (L₁.obj c)) := by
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
