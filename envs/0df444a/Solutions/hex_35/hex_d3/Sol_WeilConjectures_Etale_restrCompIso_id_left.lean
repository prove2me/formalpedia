-- Prove2me | solution 1 for WeilConjectures.Etale.restrCompIso_id_left
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T22:49:17.628677+00:00
-- url     : https://prove2.me/submissions/778e1b7f-c69e-4012-9fe9-86ea1370bb9f

import Mathlib
import Theorems.hex_bb.hex_9a.Thm_WeilConjectures_Etale_restrIdIso_eq_site

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.restrCompIso_id_left`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open private FiniteFields.Etale.smallEtaleBaseChangeIdIso from Definitions.hex_cf.hex_4b.Def_FiniteFields_Etale_FunctorialityIdentity

namespace WeilConjectures.Etale

variable {X : Scheme.{0}}

private theorem chainU {C₀ : Type*} [Category* C₀] {A B D : C₀} (f : A ⟶ B) (g : B ⟶ D)
    {k : A ⟶ D} (h : f ≫ g = k) : f ≫ 𝟙 B ≫ g = k := by
  rw [Category.id_comp, h]

private theorem restr_eqToHom_app {A B : Scheme.{0}} {e e' : A ⟶ B} [Etale e] [Etale e'] (h : e = e')
    (hr : restr e = restr e') (F : SmallEtaleAbelianSheaf B) (U : (SmallEtaleSite A)ᵒᵖ) :
    ((eqToHom hr).app F).hom.app U =
      F.obj.map (eqToHom (by subst h; rfl : Opposite.op ((etaleMap e).obj U.unop) =
        Opposite.op ((etaleMap e').obj U.unop))) := by
  subst h
  simp

/-- Unit axiom for the composition of étale restrictions -/
theorem _root_.solution {T : Scheme.{0}} (u : X ⟶ T) [Etale u] :
    (restrCompIso (𝟙 X) u).hom ≫ Functor.whiskerLeft (restr u) (restrIdIso X).hom ≫
        (Functor.rightUnitor (restr u)).hom =
      eqToHom (by simp only [Category.id_comp]) := by
  rw [restrIdIso_eq_site]
  ext F U : 5
  rw [restr_eqToHom_app (Category.id_comp u)]
  simp [restrCompIso, etaleMapCompIso, etaleMapIdIso]
  refine chainU _ _ ?_
  erw [← F.obj.map_comp, ← F.obj.map_id]
  congr 1

end WeilConjectures.Etale
end

end
