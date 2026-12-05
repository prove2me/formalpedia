-- Prove2me | Definitions.hex_96.hex_33.Def_WeilConjectures_CurveTrace_PerfectFiniteTorComplexTotal
-- name    : WeilConjectures_CurveTrace_PerfectFiniteTorComplexTotal
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T20:46:12.901821+00:00
-- url     : https://prove2.me/theorems/9633be1c-3be8-5a08-8a8a-51bb83770c36
-- title:
--   Global sections of total Godement resolutions as $\mathbb Z/n$-module complexes
-- statement:
--   - `killedProperty`, `Category X n`: complexes of abelian sheaves killed by $n$.
--   - `sectionsFunctor X`: global sections of the extended Godement resolution, additive (instance); `bicomplexFunctor`: applied termwise; totals exist (instance); `abelianTotalFunctor`: the total complex.
--   - `lambdaTotal`, `forgetTotalIso`, `totalMap`, `totalFunctor`: the same as complexes of $\mathbb Z/n$-modules; `derivedFunctor`: its image in the derived category, which computes $R\Gamma$.
-- source:
--   SGA 4, tome 3 (M. Artin, A. Grothendieck, J.-L. Verdier, reedition), Exposé XVII, 4.2.9: Godement resolution of a complex, the simple complex associated with the double complex $C^*L$, p. 214 of the PDF. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_5c.hex_f8.Def_WeilConjectures_CurveTrace_PerfectGodementSectionsColimits
import Definitions.hex_f4.hex_94.Def_WeilConjectures_CurveTrace_PerfectTrivialGroupScalars
import Definitions.hex_c6.hex_40.Def_WeilConjectures_CurveTrace_PerfectZModComplexMapLift

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Global sections of total Godement resolutions as $\mathbb Z/n$-module complexes -/

noncomputable section
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits HomologicalComplex AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.CurveTrace.CoefficientComplex

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable (X : Scheme.{0}) (n : ℕ)

/-- The property of a complex of sheaves of being killed by `n`. -/
def killedProperty : ObjectProperty (CochainComplex (SmallEtaleAbelianSheaf X) ℤ) :=
  fun K => n • 𝟙 K = 0

/-- Complexes of abelian sheaves killed by `n`. -/
abbrev Category := (killedProperty X n).FullSubcategory

/-- Global sections of the extended Godement resolution. -/
def sectionsFunctor : SmallEtaleAbelianSheaf X ⥤ CochainComplex Ab.{1} ℤ :=
  Godement.Normalized.natSectionsFunctor X ⋙ ComplexShape.embeddingUpNat.extendFunctor Ab.{1}

/-- That functor is additive. Registered as an instance. -/
instance sectionsFunctor_additive : (sectionsFunctor X).Additive := by
  unfold sectionsFunctor
  infer_instance

/-- The double complex of global sections of Godement resolutions. -/
def bicomplexFunctor : CochainComplex (SmallEtaleAbelianSheaf X) ℤ ⥤
    HomologicalComplex₂ Ab.{1} (ComplexShape.up ℤ) (ComplexShape.up ℤ) :=
  (sectionsFunctor X).mapHomologicalComplex (ComplexShape.up ℤ)

/-- Double complexes of abelian groups have totals. Registered as an instance. -/
instance hasTotal (B : HomologicalComplex₂ Ab.{1} (ComplexShape.up ℤ) (ComplexShape.up ℤ)) :
    B.HasTotal (ComplexShape.up ℤ) := by
  intro q
  infer_instance

/-- The double complex functor is additive. Registered as an instance. -/
instance bicomplexFunctor_additive : (bicomplexFunctor X).Additive := by
  unfold bicomplexFunctor
  infer_instance

/-- The total complex of global sections of Godement resolutions. -/
def abelianTotalFunctor : CochainComplex (SmallEtaleAbelianSheaf X) ℤ ⥤ CochainComplex Ab.{1} ℤ :=
  bicomplexFunctor X ⋙ HomologicalComplex₂.totalFunctor Ab.{1}
    (ComplexShape.up ℤ) (ComplexShape.up ℤ) (ComplexShape.up ℤ)

theorem totalTermKilled (K : Category X n) (q : ℤ) :
    n • 𝟙 (((abelianTotalFunctor X).obj K.obj).X q) = 0 := by
  let B := (bicomplexFunctor X).obj K.obj
  apply HomologicalComplex₂.total.hom_ext (K := B)
  intro i j hij
  have hk : n • 𝟙 ((B.X i).X j) = 0 :=
    TorsionActions.mapKilled (bicomplexFunctor X ⋙
      HomologicalComplex.eval _ (ComplexShape.up ℤ) i ⋙
      HomologicalComplex.eval _ (ComplexShape.up ℤ) j) n K.obj K.property
  calc
    B.ιTotal (ComplexShape.up ℤ) i j q hij ≫ (n • 𝟙 _) =
        (n • 𝟙 ((B.X i).X j)) ≫ B.ιTotal (ComplexShape.up ℤ) i j q hij := by simp
    _ = B.ιTotal (ComplexShape.up ℤ) i j q hij ≫ 0 := by rw [hk]; simp

/-- The total complex as a complex of `ZMod n`-modules. -/
def lambdaTotal (K : Category X n) : CochainComplex (ModuleCat.{1} (ZMod n)) ℤ :=
  ((TrivialGroupScalars.scalarFunctor n).mapHomologicalComplex (ComplexShape.up ℤ)).obj
    (TorsionActions.liftComplex n ((abelianTotalFunctor X).obj K.obj)
      (totalTermKilled X n K) (1 : PUnit →* End _))

/-- The `ZMod n`-module total complex recovers the abelian one. -/
def forgetTotalIso (K : Category X n) :
    (((forget₂ (ModuleCat.{1} (ZMod n)) Ab.{1}).mapHomologicalComplex (ComplexShape.up ℤ)).obj
      (lambdaTotal X n K)) ≅ (abelianTotalFunctor X).obj K.obj :=
  TorsionActions.forgetLiftComplexIso n ((abelianTotalFunctor X).obj K.obj)
    (totalTermKilled X n K) (1 : PUnit →* End _)

/-- The map of total complexes induced by a map of complexes. -/
def totalMap {K L : Category X n} (f : K ⟶ L) : lambdaTotal X n K ⟶ lambdaTotal X n L :=
  zmodComplexMapLift n
    ((forgetTotalIso X n K).hom ≫ (abelianTotalFunctor X).map f.hom ≫ (forgetTotalIso X n L).inv)

theorem totalMap_forget {K L : Category X n} (f : K ⟶ L) :
    ((forget₂ (ModuleCat.{1} (ZMod n)) Ab.{1}).mapHomologicalComplex (ComplexShape.up ℤ)).map
      (totalMap X n f) =
    (forgetTotalIso X n K).hom ≫ (abelianTotalFunctor X).map f.hom ≫ (forgetTotalIso X n L).inv :=
  zmodComplexMapLift_forget n _

/-- The total complex of global sections as a functor to `ZMod n`-module complexes. -/
def totalFunctor : Category X n ⥤ CochainComplex (ModuleCat.{1} (ZMod n)) ℤ where
  obj := lambdaTotal X n
  map f := totalMap X n f
  map_id K := by
    let V := (forget₂ (ModuleCat.{1} (ZMod n)) Ab.{1}).mapHomologicalComplex (ComplexShape.up ℤ)
    apply V.map_injective
    rw [totalMap_forget]
    change (forgetTotalIso X n K).hom ≫ (abelianTotalFunctor X).map (𝟙 K.obj) ≫
      (forgetTotalIso X n K).inv = V.map (𝟙 _)
    rw [(abelianTotalFunctor X).map_id, Category.id_comp, Iso.hom_inv_id, V.map_id]
  map_comp {K L M} f g := by
    let V := (forget₂ (ModuleCat.{1} (ZMod n)) Ab.{1}).mapHomologicalComplex (ComplexShape.up ℤ)
    apply V.map_injective
    rw [V.map_comp, totalMap_forget, totalMap_forget, totalMap_forget]
    change (forgetTotalIso X n K).hom ≫ (abelianTotalFunctor X).map (f.hom ≫ g.hom) ≫
      (forgetTotalIso X n M).inv = _
    rw [(abelianTotalFunctor X).map_comp]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]

theorem forgetTotalIso_naturality {K L : Category X n} (f : K ⟶ L) :
    ((forget₂ (ModuleCat.{1} (ZMod n)) Ab.{1}).mapHomologicalComplex (ComplexShape.up ℤ)).map
      ((totalFunctor X n).map f) ≫ (forgetTotalIso X n L).hom =
        (forgetTotalIso X n K).hom ≫ (abelianTotalFunctor X).map f.hom := by
  change ((forget₂ (ModuleCat.{1} (ZMod n)) Ab.{1}).mapHomologicalComplex
    (ComplexShape.up ℤ)).map (totalMap X n f) ≫ (forgetTotalIso X n L).hom = _
  rw [totalMap_forget]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]

attribute [local instance] WeilConjectures.Etale.hasDerivedCategoryModuleCat

/-- The total complex of global sections in the derived category of `ZMod n`-modules. -/
def derivedFunctor : Category X n ⥤ DerivedCategory (ModuleCat.{1} (ZMod n)) :=
  totalFunctor X n ⋙ DerivedCategory.Q

end WeilConjectures.CurveTrace.CoefficientComplex


