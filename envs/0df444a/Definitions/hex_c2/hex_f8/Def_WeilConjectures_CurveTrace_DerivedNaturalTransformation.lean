-- Prove2me | Definitions.hex_c2.hex_f8.Def_WeilConjectures_CurveTrace_DerivedNaturalTransformation
-- name    : WeilConjectures_CurveTrace_DerivedNaturalTransformation
-- status  : Definition
-- author  : @Idealson
-- created : 2026-11-27T12:54:22.16637+00:00
-- url     : https://prove2.me/theorems/c2f83196-9e06-4ea5-b6b0-77143750b0a2
-- title:
--   The natural transformation of right derived functors induced by a natural transformation of additive functors
-- statement:
--   Let $\alpha:F\to G$ be a natural transformation of additive functors.
--
--   - Between preadditive categories, $\alpha$ induces a natural transformation between the functors induced by $F$ and $G$ on bounded-below homotopy categories $K^+$.
--   - Between abelian categories with derived categories, the source having enough injectives, $\alpha$ induces a natural transformation $R^+\alpha:R^+F\to R^+G$ of right derived functors $D^+\to D^+$, compatible with the units: for every $K$ in $K^+$, the unit of $F$ at $K$ followed by $R^+\alpha$ equals $\alpha(K)$ followed by the unit of $G$ at $K$.
--
--   **Formalization Note.** $R^+\alpha$ is Mathlib's `Functor.rightDerivedNatTrans` applied to the right derived functors `Functor.rightDerivedFunctorPlus`.
-- source:
--   Auxiliary statement of this formalization (standard homological algebra, no specific source). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
import Mathlib.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlus
import Mathlib.CategoryTheory.Abelian.Injective.Ext
import Definitions.hex_23.hex_42.Def_WeilConjectures_CurveTrace_DerivedResolution

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # The natural transformation of right derived functors induced by a natural transformation of additive functors -/

noncomputable section
open CategoryTheory

namespace WeilConjectures.CurveTrace.DerivedResolution

section Homotopy

variable {C D : Type*} [Category* C] [Category* D] [Preadditive C] [Preadditive D]
  {F G : C ⥤ D} [F.Additive] [G.Additive] (α : F ⟶ G)

/-- The natural transformation between the functors induced on bounded-below homotopy categories by a natural transformation of additive functors. -/
def mapHomotopyPlus : F.mapHomotopyCategoryPlus ⟶ G.mapHomotopyCategoryPlus where
  app K := ObjectProperty.homMk
    ((NatTrans.mapHomotopyCategory α (ComplexShape.up ℤ)).app K.obj)
  naturality K L f := by
    ext
    exact (NatTrans.mapHomotopyCategory α (ComplexShape.up ℤ)).naturality f.hom

end Homotopy

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
  [HasDerivedCategory C] [HasDerivedCategory D] [EnoughInjectives C]
  {F G : C ⥤ D} [F.Additive] [G.Additive] (α : F ⟶ G)

/-- The natural transformation of right derived functors `F.rightDerivedFunctorPlus ⟶ G.rightDerivedFunctorPlus` induced by `α`. -/
def rightDerivedPlusMap : F.rightDerivedFunctorPlus ⟶ G.rightDerivedFunctorPlus :=
  Functor.rightDerivedNatTrans F.rightDerivedFunctorPlus G.rightDerivedFunctorPlus
    F.rightDerivedFunctorPlusUnit G.rightDerivedFunctorPlusUnit
    (HomotopyCategory.Plus.quasiIso C)
    (Functor.whiskerRight (mapHomotopyPlus α) DerivedCategory.Plus.Qh)

theorem rightDerivedPlusMap_fac (K : HomotopyCategory.Plus C) :
    F.rightDerivedFunctorPlusUnit.app K ≫
        (rightDerivedPlusMap α).app (DerivedCategory.Plus.Qh.obj K) =
      DerivedCategory.Plus.Qh.map ((mapHomotopyPlus α).app K) ≫
        G.rightDerivedFunctorPlusUnit.app K := by
  exact Functor.rightDerivedNatTrans_app F.rightDerivedFunctorPlus G.rightDerivedFunctorPlus
    F.rightDerivedFunctorPlusUnit G.rightDerivedFunctorPlusUnit
    (HomotopyCategory.Plus.quasiIso C)
    (Functor.whiskerRight (mapHomotopyPlus α) DerivedCategory.Plus.Qh) K

end WeilConjectures.CurveTrace.DerivedResolution


