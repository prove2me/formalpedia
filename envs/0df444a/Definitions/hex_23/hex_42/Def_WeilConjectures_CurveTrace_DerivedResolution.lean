-- Prove2me | Definitions.hex_23.hex_42.Def_WeilConjectures_CurveTrace_DerivedResolution
-- name    : WeilConjectures_CurveTrace_DerivedResolution
-- status  : Definition
-- author  : @Idealson
-- created : 2026-11-27T12:28:46.370854+00:00
-- url     : https://prove2.me/theorems/23426ba7-0e61-48cb-98bf-cc51cd2eac63
-- title:
--   The right derived functor of an additive functor at an object, computed by an injective resolution
-- statement:
--   Let $\mathcal C,\mathcal D$ be abelian categories with derived categories, $\mathcal C$ with enough injectives, and $F:\mathcal C\to\mathcal D$ an additive functor (no exactness assumed). For an object $A$, $A[0]$ denotes the complex with $A$ in degree $0$, seen as a bounded-below complex.
--
--   For every injective resolution $A\to I^\bullet$ there is an isomorphism in $D(\mathcal D)$
--   $$R^+F(A[0])\;\cong\;F(I^\bullet),$$
--   where $R^+F:D^+(\mathcal C)\to D^+(\mathcal D)$ is the right derived functor on bounded-below derived categories, its value is viewed in $D(\mathcal D)$, and $F(I^\bullet)$ is the image in $D(\mathcal D)$ of the complex obtained by applying $F$ termwise. It is built from the unit of the derived functor, which is invertible on complexes of injectives.
--
--   **Formalization Note.** $R^+F$ is Mathlib's `Functor.rightDerivedFunctorPlus`; the isomorphism is a construction (`def`), whose components are not described further in this file.
-- source:
--   Stacks Project, chapter Derived Categories (chapter PDF compiled 2026-07-14), Lemma 20.1 (tag 05TH), p. 71. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
import Mathlib.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlus
import Mathlib.CategoryTheory.Abelian.Injective.Ext

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # The right derived functor of an additive functor at an object, computed by an injective resolution -/

noncomputable section
open CategoryTheory

namespace WeilConjectures.CurveTrace.DerivedResolution

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
  [HasDerivedCategory C] [HasDerivedCategory D] [EnoughInjectives C]

/-- The complex with `A` in degree `0`, as a bounded-below cochain complex. -/
abbrev singlePlus (A : C) : CochainComplex.Plus C :=
  ⟨(CochainComplex.singleFunctor C 0).obj A, 0, inferInstance⟩

/-- For an injective resolution `I` of `A`, the isomorphism between the right derived functor of `F` at `A` and the image in the derived category of `F` applied to `I`. -/
def resolutionIso {A : C} (I : InjectiveResolution A) (F : C ⥤ D) [F.Additive] :
    DerivedCategory.Plus.ι.obj (F.rightDerivedFunctorPlus.obj
      (DerivedCategory.Plus.Q.obj (singlePlus A))) ≅
    DerivedCategory.Q.obj
      ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj I.cochainComplex) := by
  let L : CochainComplex.Plus C := ⟨I.cochainComplex, 0, inferInstance⟩
  let s : singlePlus A ⟶ L := ObjectProperty.homMk I.ι'
  have hs : HomotopyCategory.Plus.quasiIso C
      ((HomotopyCategory.Plus.quotient C).map s) :=
    (HomotopyCategory.quotient_map_mem_quasiIso_iff I.ι').2
      ((HomologicalComplex.mem_quasiIso_iff _).2 inferInstance)
  have : IsIso (DerivedCategory.Plus.Qh.map
      ((HomotopyCategory.Plus.quotient C).map s)) :=
    Localization.inverts _ (HomotopyCategory.Plus.quasiIso C) _ hs
  let e := asIso (DerivedCategory.Plus.Qh.map
    ((HomotopyCategory.Plus.quotient C).map s))
  have : ∀ n : ℤ, Injective (L.obj.X n) := fun _ => inferInstance
  have : IsIso (F.rightDerivedFunctorPlusUnit.app
      ((HomotopyCategory.Plus.quotient C).obj L)) := inferInstance
  exact DerivedCategory.Plus.ι.mapIso
      (F.rightDerivedFunctorPlus.mapIso e ≪≫
        (asIso (F.rightDerivedFunctorPlusUnit.app
          ((HomotopyCategory.Plus.quotient C).obj L))).symm) ≪≫
    (DerivedCategory.quotientCompQhIso D).app
      ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj I.cochainComplex)

end WeilConjectures.CurveTrace.DerivedResolution


