-- Prove2me | Definitions.hex_8a.hex_03.Def_WeilConjectures_CurveTrace_CocycleSingleFunctorTerms
-- name    : WeilConjectures_CurveTrace_CocycleSingleFunctorTerms
-- status  : Definition
-- author  : @Idealson
-- created : 2026-11-27T13:25:03.113808+00:00
-- url     : https://prove2.me/theorems/8a0374aa-172c-559b-b917-710537842e58
-- title:
--   Degree-$q$ component of a cocycle from a complex concentrated in degree 0, after composition
-- statement:
--   Let $\mathcal C$ be an abelian category, $A$ an object, $K$ a cochain complex indexed by $\mathbb Z$ and $z$ a cocycle of degree $q$ from $A[0]$ to $K$; its only component is a map $z_0:A\to K^q$.
--
--   - For a map of complexes $b:K\to L$, the component of $z$ followed by $b$ is $z_0$ followed by $b^q$.
--   - For $a:A'\to A$, the component of $a[0]$ followed by $z$ is $a$ followed by $z_0$.
--
--   **Formalization Note.** The component is read through Mathlib's `Cochain.fromSingleEquiv`. The file declares a functor `F` as a section variable that no statement uses.
-- source:
--   Auxiliary statement of this formalization (standard homological algebra, no specific source). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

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

/-! # Degree-$q$ component of a cocycle from a complex concentrated in degree 0, after composition -/

noncomputable section
open CategoryTheory HomologicalComplex CochainComplex HomComplex

namespace WeilConjectures.CurveTrace

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
  (F : C ⥤ D) [F.Additive] {A : C} {K : CochainComplex C ℤ} {q : ℤ}
  (z : Cocycle ((singleFunctor C 0).obj A) K q)

theorem cocycleFromSingle_postcompTerm {L : CochainComplex C ℤ} (b : K ⟶ L) :
    Cochain.fromSingleEquiv (zero_add q) (z.postcomp b).1 =
      Cochain.fromSingleEquiv (zero_add q) z.1 ≫ b.f q := by
  change (singleObjXSelf (ComplexShape.up ℤ) 0 A).inv ≫
      (z.1.comp (Cochain.ofHom b) (add_zero q)).v 0 q (zero_add q) =
    ((singleObjXSelf (ComplexShape.up ℤ) 0 A).inv ≫ z.1.v 0 q (zero_add q)) ≫ b.f q
  rw [Cochain.comp_v _ _ (add_zero q) 0 q q (zero_add q) (add_zero q), Cochain.ofHom_v]
  exact (Category.assoc _ _ _).symm

theorem cocycleFromSingle_precompTerm {A' : C} (a : A' ⟶ A) :
    Cochain.fromSingleEquiv (zero_add q) (z.precomp ((singleFunctor C 0).map a)).1 =
      a ≫ Cochain.fromSingleEquiv (zero_add q) z.1 := by
  change (singleObjXSelf (ComplexShape.up ℤ) 0 A').inv ≫
      ((Cochain.ofHom ((singleFunctor C 0).map a)).comp z.1 (zero_add q)).v 0 q (zero_add q) =
    a ≫ ((singleObjXSelf (ComplexShape.up ℤ) 0 A).inv ≫ z.1.v 0 q (zero_add q))
  rw [Cochain.comp_v _ _ (zero_add q) 0 0 q rfl (zero_add q), Cochain.ofHom_v]
  change (singleObjXSelf (ComplexShape.up ℤ) 0 A').inv ≫
      ((HomologicalComplex.single C (ComplexShape.up ℤ) 0).map a).f 0 ≫ z.1.v 0 q (zero_add q) = _
  rw [single_map_f_self]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]

end WeilConjectures.CurveTrace


