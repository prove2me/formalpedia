-- Prove2me | Definitions.hex_7d.hex_88.Def_WeilConjectures_TraceFormula_ProjLeray
-- name    : WeilConjectures_TraceFormula_ProjLeray
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T19:38:57.429563+00:00
-- url     : https://prove2.me/theorems/7d88560e-852b-569b-9913-4a93df606998
-- title:
--   Derived pushforward on injective complexes and global sections
-- statement:
--   - `injComplexIso`, `plusQIso`: the right derived functor on a bounded-below complex of injectives is the termwise image.
--   - $g_*$ is additive and preserves injectives; global sections after $g_*$ are global sections (`sectionsPushforwardIso`).
--   - `derivedPush`, `HH`, `single`, `pushPlus`, `resPlus`, `derivedPushIso`: $Rg_*$ of $F[0]$ computed by an injective resolution.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_4b.hex_13.Def_WeilConjectures_CurveTrace_PerfectCompactSupportDerived

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Derived pushforward on injective complexes and global sections -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite

namespace WeilConjectures.TraceFormula.Proj

open WeilConjectures.Etale WeilConjectures.CurveTrace

section General

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
  [HasDerivedCategory C] [HasDerivedCategory D] [EnoughInjectives C]

/-- The right derived functor of `F` on a bounded-below complex of injectives is `F` applied termwise. -/
def injComplexIso (F : C ⥤ D) [F.Additive] (L : CochainComplex.Plus C)
    (hL : ∀ n, Injective (L.obj.X n)) :
    DerivedCategory.Plus.ι.obj (F.rightDerivedFunctorPlus.obj (DerivedCategory.Plus.Q.obj L)) ≅
      DerivedCategory.Q.obj ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj L.obj) := by
  have : ∀ n : ℤ, Injective (L.obj.X n) := hL
  have : IsIso (F.rightDerivedFunctorPlusUnit.app
      ((HomotopyCategory.Plus.quotient C).obj L)) := inferInstance
  exact DerivedCategory.Plus.ι.mapIso
      (asIso (F.rightDerivedFunctorPlusUnit.app
        ((HomotopyCategory.Plus.quotient C).obj L))).symm ≪≫
    (DerivedCategory.quotientCompQhIso D).app
      ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj L.obj)

/-- The localization of a bounded-below complex, seen in the unbounded derived category. -/
def plusQIso (L : CochainComplex.Plus C) :
    DerivedCategory.Plus.ι.obj (DerivedCategory.Plus.Q.obj L) ≅ DerivedCategory.Q.obj L.obj :=
  (DerivedCategory.quotientCompQhIso C).app L.obj

end General

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale
attribute [local instance] WeilConjectures.Etale.hasDerivedCategoryAb

variable {X Y : Scheme.{0}} (g : Y ⟶ X)

/-- Pushforward of abelian étale sheaves is additive. Registered as an instance. -/
instance pushforward_additive : (smallEtalePushforward g).Additive :=
  have : (smallEtalePushforward g).IsRightAdjoint :=
    (smallEtalePullbackPushforwardAdjunction g).isRightAdjoint
  Functor.additive_of_preserves_binary_products _

lemma injective_pushforward (I : SmallEtaleAbelianSheaf Y) [Injective I] :
    Injective ((smallEtalePushforward g).obj I) :=
  (smallEtalePullbackPushforwardAdjunction g).map_injective _ inferInstance

/-- Global sections of `g_* G` are global sections of `G`. -/
def sectionsPushforwardIso :
    smallEtalePushforward g ⋙ (CompactSupportModel.sectionsFunctor (X := X)) ≅
      CompactSupportModel.sectionsFunctor (X := Y) :=
  NatIso.ofComponents (fun G ↦ AddEquiv.toAddCommGrpIso
      (((smallEtalePullbackPushforwardAdjunction g).homAddEquiv _ _).symm.trans
        { toEquiv := (constIso g (AddCommGrpCat.of (ULift ℤ))).homCongr (Iso.refl G)
          map_add' := fun a b ↦ by simp; rfl })) (by
    intro G G' φ
    ext x
    change (constIso g _).inv ≫ ((smallEtalePullbackPushforwardAdjunction g).homEquiv _ _).symm
        (x ≫ (smallEtalePushforward g).map φ) ≫ 𝟙 _ =
      ((constIso g _).inv ≫ ((smallEtalePullbackPushforwardAdjunction g).homEquiv _ _).symm x ≫
        𝟙 _) ≫ φ
    erw [Adjunction.homEquiv_naturality_right_symm]
    simp)

/-- The right derived pushforward on bounded-below derived categories. -/
abbrev derivedPush : DerivedCategory.Plus (SmallEtaleAbelianSheaf Y) ⥤
    DerivedCategory.Plus (SmallEtaleAbelianSheaf X) :=
  (smallEtalePushforward g).rightDerivedFunctorPlus

/-- The `q`-th cohomology group of `X` with coefficients in `K`. -/
abbrev HH (X : Scheme.{0}) (q : ℤ) (K : DerivedCategory.Plus (SmallEtaleAbelianSheaf X)) :
    Ab.{1} :=
  (DerivedCategory.Plus.homologyFunctor Ab.{1} q).obj
    ((CompactSupportModel.derivedGlobalSections (X := X)).obj K)

/-- The sheaf `F` placed in degree 0, in the bounded-below derived category. -/
abbrev single (F : SmallEtaleAbelianSheaf Y) : DerivedCategory.Plus (SmallEtaleAbelianSheaf Y) :=
  DerivedCategory.Plus.Q.obj (DerivedResolution.singlePlus F)

/-- Termwise pushforward of a bounded-below complex. -/
abbrev pushPlus (L : CochainComplex.Plus (SmallEtaleAbelianSheaf Y)) :
    CochainComplex.Plus (SmallEtaleAbelianSheaf X) :=
  (smallEtalePushforward g).mapCochainComplexPlus.obj L

/-- An injective resolution, as a bounded-below complex. -/
abbrev resPlus {F : SmallEtaleAbelianSheaf Y} (I : InjectiveResolution F) :
    CochainComplex.Plus (SmallEtaleAbelianSheaf Y) :=
  ⟨I.cochainComplex, 0, inferInstance⟩

/-- `Rg_*(F[0])` is the pushforward of an injective resolution of `F`. -/
def derivedPushIso {F : SmallEtaleAbelianSheaf Y} (I : InjectiveResolution F) :
    (derivedPush g).obj (single F) ≅ DerivedCategory.Plus.Q.obj (pushPlus g (resPlus I)) :=
  DerivedCategory.Plus.ι.preimageIso
    (DerivedResolution.resolutionIso I (smallEtalePushforward g) ≪≫
      (plusQIso (pushPlus g (resPlus I))).symm)

end WeilConjectures.TraceFormula.Proj


