-- Prove2me | solution 1 for WeilConjectures.CurveTrace.cocycleFunctorMap_fromSingleTerm
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-11-28T17:42:38.014014+00:00
-- url     : https://prove2.me/submissions/8328ec8d-979c-45e4-a607-ca240b94bb92

import Mathlib.Algebra.Homology.HomotopyCategory.HomComplexShift
import Mathlib.Algebra.Homology.HomotopyCategory.HomComplexSingle
import Mathlib.Algebra.Homology.HomotopyCategory.Shift
import Mathlib.Algebra.Homology.HomotopyCategory.SingleFunctors
import Mathlib.CategoryTheory.Shift.ShiftedHom
import Definitions.hex_66.hex_91.Def_WeilConjectures_CurveTrace_CocycleFunctorMap

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.CurveTrace.cocycleFunctorMap_fromSingleTerm`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section
open CategoryTheory HomologicalComplex CochainComplex HomComplex

namespace WeilConjectures.CurveTrace

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
  (F : C ⥤ D) [F.Additive] {A : C} {K : CochainComplex C ℤ} {q : ℤ}
  (z : Cocycle ((singleFunctor C 0).obj A) K q)

/-- The image of a cocycle from a complex in degree 0 under an additive functor, read on the degree-0 term -/
theorem _root_.solution :
    Cochain.fromSingleEquiv (zero_add q)
        (((cocycleFunctorMap F z).precomp
          ((singleMapHomologicalComplex F (ComplexShape.up ℤ) 0).inv.app A)).1) =
      F.map (Cochain.fromSingleEquiv (zero_add q) z.1) := by
  let α := (singleMapHomologicalComplex F (ComplexShape.up ℤ) 0).inv.app A
  have hs :
      (((cocycleFunctorMap F z).precomp α).1).v 0 q (zero_add q) =
        α.f 0 ≫ F.map (z.1.v 0 q (zero_add q)) := by
    change ((Cochain.ofHom α).comp (z.1.map F) (zero_add q)).v 0 q (zero_add q) = _
    rw [Cochain.comp_v _ _ (zero_add q) 0 0 q rfl (zero_add q)]
    simp only [Cochain.ofHom_v, Cochain.map_v]
  change (singleObjXSelf (ComplexShape.up ℤ) 0 (F.obj A)).inv ≫
      (((cocycleFunctorMap F z).precomp α).1).v 0 q (zero_add q) =
    F.map ((singleObjXSelf (ComplexShape.up ℤ) 0 A).inv ≫ z.1.v 0 q (zero_add q))
  rw [hs]
  dsimp only [α]
  rw [singleMapHomologicalComplex_inv_app_self]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, Functor.map_comp]

end WeilConjectures.CurveTrace
end

end
