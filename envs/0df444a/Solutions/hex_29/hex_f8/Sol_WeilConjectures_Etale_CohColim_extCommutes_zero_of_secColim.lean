-- Prove2me | solution 1 for WeilConjectures.Etale.CohColim.extCommutes_zero_of_secColim
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T05:21:40.565437+00:00
-- url     : https://prove2.me/submissions/20def2b3-bfe2-446f-9018-bb085486ea85

import Mathlib
import Definitions.hex_55.hex_59.Def_WeilConjectures_Etale_CohColimEtale

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.CohColim.extCommutes_zero_of_secColim`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite Abelian AlgebraicGeometry

namespace WeilConjectures.Etale.CohColim

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

universe u uK vK

section Zero

variable {C : Type (u + 1)} [Category.{u} C] [HasFiniteWidePullbacks C]
  {J : GrothendieckTopology C}
  [HasSheafify J AddCommGrpCat.{u + 1}] [HasExt.{u + 1} (Sheaf J AddCommGrpCat.{u + 1})]
  {K : Type uK} [Category.{vK} K] [IsFiltered K]
  [PreservesColimitsOfShape K (forget AddCommGrpCat.{u + 1})]
  {D : K ⥤ Sheaf J AddCommGrpCat.{u + 1}} {c : Cocone D}

/-- Ext^0 out of a free sheaf commutes with a colimit when sections do -/
theorem _root_.solution {U : C} (hU : SecColim c U) :
    ExtCommutes (freeSheaf J U) D c 0 where
  surj z := by
    obtain ⟨k, t, ht⟩ := sec_exists_rep hU (extFreeZeroEquiv J U c.pt z)
    refine ⟨k, (extFreeZeroEquiv J U (D.obj k)).symm t, (extFreeZeroEquiv J U c.pt).injective ?_⟩
    have h1 : extFreeZeroEquiv J U c.pt
        (push (c.ι.app k) ((extFreeZeroEquiv J U (D.obj k)).symm t)) =
          (c.ι.app k).hom.app (op U) (extFreeZeroEquiv J U (D.obj k)
            ((extFreeZeroEquiv J U (D.obj k)).symm t)) :=
      extFreeZeroEquiv_comp J _ (c.ι.app k)
    rw [h1, Equiv.apply_symm_apply]
    exact ht
  inj k x hx := by
    have h1 : (c.ι.app k).hom.app (op U) (extFreeZeroEquiv J U (D.obj k) x) =
        extFreeZeroEquiv J U c.pt (push (c.ι.app k) x) :=
      (extFreeZeroEquiv_comp J x (c.ι.app k)).symm
    rw [hx, extFreeZeroEquiv_zero] at h1
    obtain ⟨m, f, hf⟩ := sec_exists_map_eq_zero hU _ h1
    refine ⟨m, f, (extFreeZeroEquiv J U (D.obj m)).injective ?_⟩
    have h2 : extFreeZeroEquiv J U (D.obj m) (push (D.map f) x) =
        (D.map f).hom.app (op U) (extFreeZeroEquiv J U (D.obj k) x) :=
      extFreeZeroEquiv_comp J x (D.map f)
    rw [h2, hf, extFreeZeroEquiv_zero]

end Zero

end WeilConjectures.Etale.CohColim
end

end
