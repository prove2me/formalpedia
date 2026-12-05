-- Prove2me | Definitions.hex_87.hex_f5.Def_WeilConjectures_CurveTrace_HomotopyFunctorFactors
-- name    : WeilConjectures_CurveTrace_HomotopyFunctorFactors
-- status  : Definition
-- author  : @Idealson
-- created : 2026-11-27T21:00:11.677577+00:00
-- url     : https://prove2.me/theorems/87f51486-46ec-4317-9332-6a3f3bd1f657
-- title:
--   An additive functor on bounded-below complexes and on their homotopy category
-- statement:
--   Let $F:\mathcal C\to\mathcal D$ be an additive functor between preadditive categories. For a bounded-below cochain complex $K$, the image under $F$ (on homotopy categories $K^+$) of the class of $K$ is isomorphic to the class of $F(K)$; this isomorphism has identity underlying morphism, and it is natural in maps of complexes $K\to L$.
--
--   The file also declares section variables (a second functor, a natural transformation, a complex) that no declaration uses; they carry no statement.
--
--   **Formalization Note.** The isomorphism comes from Mathlib's `Functor.mapHomotopyCategoryFactors`.
-- source:
--   Auxiliary statement of this formalization (standard homological algebra, no specific source). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
import Mathlib.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlus
import Mathlib.CategoryTheory.Abelian.Injective.Ext
import Definitions.hex_c2.hex_f8.Def_WeilConjectures_CurveTrace_DerivedNaturalTransformation
import Definitions.hex_23.hex_42.Def_WeilConjectures_CurveTrace_DerivedResolution

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # An additive functor on bounded-below complexes and on their homotopy category -/

noncomputable section
open CategoryTheory

namespace WeilConjectures.CurveTrace

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {C D : Type*} [Category* C] [Category* D] [Preadditive C] [Preadditive D]
  (F : C ⥤ D) [F.Additive]

/-- The isomorphism between `F` applied on bounded-below homotopy categories to the class of `K` and the class of `F` applied to `K`. -/
def functorHomotopyPlusIso (K : CochainComplex.Plus C) :
    F.mapHomotopyCategoryPlus.obj ((HomotopyCategory.Plus.quotient C).obj K) ≅
      (HomotopyCategory.Plus.quotient D).obj (F.mapCochainComplexPlus.obj K) :=
  ObjectProperty.isoMk _ ((F.mapHomotopyCategoryFactors (ComplexShape.up ℤ)).app K.obj)

theorem functorHomotopyPlusIso_hom (K : CochainComplex.Plus C) :
    (functorHomotopyPlusIso F K).hom = 𝟙 _ := by
  ext : 1
  rfl

theorem functorHomotopyPlusIso_map {K L : CochainComplex.Plus C} (a : K ⟶ L) :
    F.mapHomotopyCategoryPlus.map ((HomotopyCategory.Plus.quotient C).map a) ≫
        (functorHomotopyPlusIso F L).hom =
      (functorHomotopyPlusIso F K).hom ≫ (HomotopyCategory.Plus.quotient D).map
        (F.mapCochainComplexPlus.map a) := by
  ext : 1
  exact (F.mapHomotopyCategoryFactors (ComplexShape.up ℤ)).hom.naturality a.hom

variable {F} {G : C ⥤ D} [G.Additive] (α : F ⟶ G) (K : CochainComplex.Plus C)

end WeilConjectures.CurveTrace


