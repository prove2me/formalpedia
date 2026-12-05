-- Prove2me | Definitions.hex_4c.hex_92.Def_WeilConjectures_PoincareDuality_TraceFKAffineCoefficientComponentCore
-- name    : WeilConjectures_PoincareDuality_TraceFKAffineCoefficientComponentCore
-- status  : Definition
-- author  : @Idealson
-- created : 2026-11-30T14:39:35.07384+00:00
-- url     : https://prove2.me/theorems/4c9277cd-c3a5-4cf7-bc54-db82c70f0082
-- title:
--   Reading components of a composite of natural isomorphisms and adjunction counits
-- statement:
--   For abstract functors $F,G,H,I,I',L,L',J,R,R'$ between categories, natural isomorphisms $c_0:I\cong I'$, $c_1:I'\cong L\circ J$, $a_0:L\cong L'$ and adjunction data, the component at an object of the composite isomorphism equals the explicit composite of the components of the pieces (`hom_app`). No scheme is involved.
-- source:
--   Auxiliary material of this formalization (category theory), with no single counterpart in the literature. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib.CategoryTheory.Whiskering

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Reading components of a composite of natural isomorphisms and adjunction counits -/

set_option autoImplicit false
set_option maxHeartbeats 400000
open CategoryTheory
universe uA uB uC uD vA vB vC vD

namespace WeilConjectures.PoincareDuality.TraceFK.CoefficientComponent

theorem hom_app {A : Type uA} {B : Type uB} {C : Type uC} {D : Type uD}
    [Category.{vA} A] [Category.{vB} B] [Category.{vC} C] [Category.{vD} D]
    (F : A ⥤ B) (G : A ⥤ C) (H : A ⥤ D)
    (I I' : B ⥤ D) (L L' : B ⥤ C) (J : C ⥤ D) (R R' : D ⥤ C)
    (c₀ : I ≅ I') (c₁ : I' ≅ L ⋙ J)
    (a₀ : L ≅ L') (a₁ : F ⋙ L' ≅ G)
    (b₀ : R ≅ R') (b₁ : H ⋙ R' ≅ G) (x : A) :
    (Functor.isoWhiskerLeft F (c₀ ≪≫ c₁) ≪≫
      (Functor.associator F L J).symm ≪≫
      Functor.isoWhiskerRight
        ((Functor.isoWhiskerLeft F a₀ ≪≫ a₁) ≪≫
          (Functor.isoWhiskerLeft H b₀ ≪≫ b₁).symm) J).hom.app x =
    c₀.hom.app (F.obj x) ≫ c₁.hom.app (F.obj x) ≫
      J.map (a₀.hom.app (F.obj x) ≫ a₁.hom.app x ≫
        b₁.inv.app x ≫ b₀.inv.app (H.obj x)) := by
  simp only [Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, NatTrans.comp_app,
    Functor.isoWhiskerLeft_hom, Functor.isoWhiskerLeft_inv,
    Functor.isoWhiskerRight_hom, Functor.whiskerLeft_app, Functor.whiskerRight_app,
    Functor.associator_inv_app, Category.id_comp, Category.comp_id, Category.assoc]

end WeilConjectures.PoincareDuality.TraceFK.CoefficientComponent


