-- Prove2me | Definitions.hex_3d.hex_89.Def_WeilConjectures_PoincareDuality_FundSuccLCDerivedExactAdj
-- name    : WeilConjectures_PoincareDuality_FundSuccLCDerivedExactAdj
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T21:09:51.278504+00:00
-- url     : https://prove2.me/theorems/3d899682-66f7-5ff9-89b0-1d32232745fe
-- title:
--   Adjunctions of exact functors on derived categories
-- statement:
--   An adjunction $F\dashv G$ of exact functors induces adjunctions on cochain complexes and on derived categories; the unit stays an isomorphism.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_1d.hex_11.Def_WeilConjectures_TraceFormula_AdditivityNaturalPull

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Adjunctions of exact functors on derived categories -/

noncomputable section

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits DerivedCategory

namespace WeilConjectures.PoincareDuality.FundSucc.LC

variable {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]
  {F : A ⥤ B} {G : B ⥤ A} [F.Additive] [G.Additive]

set_option backward.isDefEq.respectTransparency.types false in
/-- The adjunction induced on cochain complexes. -/
private def cochainAdjunction (a : F ⊣ G) :
    F.mapHomologicalComplex (.up ℤ) ⊣ G.mapHomologicalComplex (.up ℤ) :=
  Adjunction.mkOfUnitCounit
    { unit :=
        { app := fun K ↦
            { f := fun i ↦ a.unit.app (K.X i)
              comm' := fun i j _ ↦ (a.unit.naturality (K.d i j)).symm }
          naturality := by
            intro K L f
            ext i
            exact a.unit.naturality (f.f i) }
      counit :=
        { app := fun K ↦
            { f := fun i ↦ a.counit.app (K.X i)
              comm' := fun i j _ ↦ (a.counit.naturality (K.d i j)).symm }
          naturality := by
            intro K L f
            ext i
            exact a.counit.naturality (f.f i) }
      left_triangle := by
        ext K i
        simp only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.whiskerLeft_app,
          Functor.associator_hom_app, HomologicalComplex.comp_f, HomologicalComplex.id_f]
        change F.map (a.unit.app (K.X i)) ≫ 𝟙 _ ≫ a.counit.app (F.obj (K.X i)) = 𝟙 _
        rw [Category.id_comp]
        exact a.left_triangle_components (K.X i)
      right_triangle := by
        ext K i
        simp only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.whiskerLeft_app,
          Functor.associator_inv_app, HomologicalComplex.comp_f, HomologicalComplex.id_f]
        change a.unit.app (G.obj (K.X i)) ≫ 𝟙 _ ≫ G.map (a.counit.app (K.X i)) = 𝟙 _
        rw [Category.id_comp]
        exact a.right_triangle_components (K.X i) }

variable [HasDerivedCategory A] [HasDerivedCategory B]
  [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  [PreservesFiniteLimits G] [PreservesFiniteColimits G]

/-- The adjunction induced on derived categories by exact adjoint functors. -/
def exactDerivedAdjunction (a : F ⊣ G) : F.mapDerivedCategory ⊣ G.mapDerivedCategory := by
  let QA : CochainComplex A ℤ ⥤ DerivedCategory A := DerivedCategory.Q
  let QB : CochainComplex B ℤ ⥤ DerivedCategory B := DerivedCategory.Q
  letI : CatCommSq (F.mapHomologicalComplex (.up ℤ)) QA QB F.mapDerivedCategory :=
    ⟨F.mapDerivedCategoryFactors.symm⟩
  letI : CatCommSq (G.mapHomologicalComplex (.up ℤ)) QB QA G.mapDerivedCategory :=
    ⟨G.mapDerivedCategoryFactors.symm⟩
  exact (cochainAdjunction a).localization QA (HomologicalComplex.quasiIso A (.up ℤ))
    QB (HomologicalComplex.quasiIso B (.up ℤ)) _ _

set_option backward.isDefEq.respectTransparency.types false in

lemma isIso_exactDerivedAdjunction_unit_app (a : F ⊣ G) [IsIso a.unit] (K : DerivedCategory A) :
    IsIso ((exactDerivedAdjunction a).unit.app K) := by
  let Q : CochainComplex A ℤ ⥤ DerivedCategory A := DerivedCategory.Q
  let e := Q.objObjPreimageIso K
  rw [← NatTrans.isIso_app_iff_of_iso (exactDerivedAdjunction a).unit e]
  let C := Q.objPreimage K
  change IsIso ((exactDerivedAdjunction a).unit.app (Q.obj C))
  have (i : ℤ) : IsIso (((cochainAdjunction a).unit.app C).f i) := by
    change IsIso (a.unit.app (C.X i))
    infer_instance
  have := HomologicalComplex.Hom.isIso_of_components ((cochainAdjunction a).unit.app C)
  unfold exactDerivedAdjunction
  rw [Adjunction.localization_unit_app]
  infer_instance

end WeilConjectures.PoincareDuality.FundSucc.LC


