-- Prove2me | Definitions.hex_8b.hex_a1.Def_WeilConjectures_Homological_MapHomologicalComplexUnit
-- name    : WeilConjectures_Homological_MapHomologicalComplexUnit
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-01T15:13:49.254674+00:00
-- url     : https://prove2.me/theorems/8ba1dfd0-97ab-58aa-aa84-4f3e0c0f5ddd
-- title:
--   Adjunctions extended to complexes and to homotopy categories
-- statement:
--   Let $F\dashv G$ be an adjunction between preadditive categories (additive functors) and $c$ a complex shape.
--
--   - `mapHomologicalComplexUnit`, `mapHomologicalComplexCounit`, `mapHomologicalComplexAdjunction`: the termwise unit and counit, and the adjunction between the induced functors on complexes of shape $c$;
--   - `mapHomotopyCategoryCatCommSq`: the square relating the termwise functor on complexes and the induced functor on homotopy categories;
--   - `mapHomotopyCategoryAdjunction`, `mapHomotopyCategoryPlusAdjunction`: the induced adjunctions on homotopy categories, and on bounded-below cochain complexes up to homotopy.
--
--   **Formalization Note.** `mapHomotopyCategoryCatCommSq` carries the attribute `instance_reducible`.
-- source:
--   Stacks Project, chapter Derived Categories (chapter PDF compiled 2026-07-14), Lemma 31.9 (tag 08BJ) and its proof (by adjointness), p. 99–100. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Adjunctions extended to complexes and to homotopy categories -/

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace WeilConjectures.Homological

variable {C D : Type*} [Category* C] [Category* D] [Preadditive C] [Preadditive D]
  {F : C ⥤ D} {G : D ⥤ C} [F.Additive] [G.Additive] {ι : Type*}

/-- The termwise unit of an adjunction, on complexes. -/
def mapHomologicalComplexUnit (adj : F ⊣ G) (c : ComplexShape ι) :
    𝟭 (HomologicalComplex C c) ⟶ F.mapHomologicalComplex c ⋙ G.mapHomologicalComplex c where
  app K :=
    { f := fun i ↦ adj.unit.app (K.X i)
      comm' := fun i j _ ↦ (adj.unit.naturality (K.d i j)).symm }
  naturality K L f := by
    ext i
    exact adj.unit.naturality (f.f i)

/-- The termwise counit of an adjunction, on complexes. -/
def mapHomologicalComplexCounit (adj : F ⊣ G) (c : ComplexShape ι) :
    G.mapHomologicalComplex c ⋙ F.mapHomologicalComplex c ⟶ 𝟭 (HomologicalComplex D c) where
  app K :=
    { f := fun i ↦ adj.counit.app (K.X i)
      comm' := fun i j _ ↦ (adj.counit.naturality (K.d i j)).symm }
  naturality K L f := by
    ext i
    exact adj.counit.naturality (f.f i)

/-- The adjunction between the functors induced on complexes. -/
def mapHomologicalComplexAdjunction (adj : F ⊣ G) (c : ComplexShape ι) :
    F.mapHomologicalComplex c ⊣ G.mapHomologicalComplex c where
  unit := mapHomologicalComplexUnit adj c
  counit := mapHomologicalComplexCounit adj c
  left_triangle_components K := by
    ext i
    change F.map (adj.unit.app (K.X i)) ≫ adj.counit.app (F.obj (K.X i)) = 𝟙 _
    exact adj.left_triangle_components (K.X i)
  right_triangle_components K := by
    ext i
    change adj.unit.app (G.obj (K.X i)) ≫ G.map (adj.counit.app (K.X i)) = 𝟙 _
    exact adj.right_triangle_components (K.X i)

/-- The commutative square relating the functor on complexes and the functor on homotopy categories. -/
@[instance_reducible]
def mapHomotopyCategoryCatCommSq (F : C ⥤ D) [F.Additive] (c : ComplexShape ι) :
    CatCommSq (F.mapHomologicalComplex c) (HomotopyCategory.quotient C c)
      (HomotopyCategory.quotient D c) (F.mapHomotopyCategory c) :=
  ⟨(F.mapHomotopyCategoryFactors c).symm⟩

/-- The adjunction induced on homotopy categories. -/
def mapHomotopyCategoryAdjunction (adj : F ⊣ G) (c : ComplexShape ι)
    [(HomotopyCategory.quotient C c).IsLocalization (HomologicalComplex.homotopyEquivalences C c)]
    [(HomotopyCategory.quotient D c).IsLocalization (HomologicalComplex.homotopyEquivalences D c)] :
    F.mapHomotopyCategory c ⊣ G.mapHomotopyCategory c :=
  letI := mapHomotopyCategoryCatCommSq F c
  letI := mapHomotopyCategoryCatCommSq G c
  (mapHomologicalComplexAdjunction adj c).localization
    (HomotopyCategory.quotient C c) (HomologicalComplex.homotopyEquivalences C c)
    (HomotopyCategory.quotient D c) (HomologicalComplex.homotopyEquivalences D c)
    (F.mapHomotopyCategory c) (G.mapHomotopyCategory c)

/-- The adjunction induced on homotopy categories of bounded-below cochain complexes. -/
def mapHomotopyCategoryPlusAdjunction (adj : F ⊣ G)
    [(HomotopyCategory.quotient C (ComplexShape.up ℤ)).IsLocalization
      (HomologicalComplex.homotopyEquivalences C (ComplexShape.up ℤ))]
    [(HomotopyCategory.quotient D (ComplexShape.up ℤ)).IsLocalization
      (HomologicalComplex.homotopyEquivalences D (ComplexShape.up ℤ))] :
    F.mapHomotopyCategoryPlus ⊣ G.mapHomotopyCategoryPlus :=
  (mapHomotopyCategoryAdjunction adj (ComplexShape.up ℤ)).restrictFullyFaithful
    (HomotopyCategory.Plus.fullyFaithfulι C) (HomotopyCategory.Plus.fullyFaithfulι D)
    (Iso.refl _) (Iso.refl _)

end WeilConjectures.Homological


