-- Prove2me | solution 1 for WeilConjectures.Homological.mapDerivedCategorySingleFunctor_homology
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T23:09:02.193953+00:00
-- url     : https://prove2.me/submissions/5c06234c-b573-4330-a4ae-cd9dd83e64a2

import Mathlib
import Theorems.hex_c6.hex_9f.Thm_WeilConjectures_Homological_cochainHomologyNatIso_single
import Theorems.hex_80.hex_ba.Thm_WeilConjectures_Homological_derivedHomologyNatIso_hom_Q
import Theorems.hex_52.hex_bb.Thm_WeilConjectures_Homological_mapDerivedCategorySingleFunctor_hom_app
import Definitions.hex_bf.hex_01.Def_AlgebraicCurve_AdelicIndex
import Definitions.hex_3c.hex_0e.Def_AlgebraicCurve_Correspondence
import Definitions.hex_23.hex_e2.Def_AlgebraicCurve_FunctionFieldWeilPairingDivisorial
import Definitions.hex_23.hex_31.Def_AlgebraicGeometry_ModulesProjPresentation
import Definitions.hex_e9.hex_c1.Def_AlgebraicGeometry_TwoAffineOpenCover
import Definitions.hex_9e.hex_0b.Def_ModularCurve_CanonicalDivisor
import Definitions.hex_59.hex_68.Def_WeilConjectures_zetaFunction

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Homological.mapDerivedCategorySingleFunctor_homology`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory CategoryTheory.Limits

open private WeilConjectures.PoincareDuality.TraceFK.derivedHomologyNatIso from Definitions.hex_b8.hex_6f.Def_WeilConjectures_PoincareDuality_TraceFKExactHomologyNat


namespace WeilConjectures.Homological

section ShortComplexSingle

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
  (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]


end ShortComplexSingle

section DerivedSingle

variable {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]
  [HasDerivedCategory A] [HasDerivedCategory B]
  (φ : A ⥤ B) [φ.Additive] [PreservesFiniteLimits φ] [PreservesFiniteColimits φ]

local notation "dHN" => WeilConjectures.PoincareDuality.TraceFK.derivedHomologyNatIso

omit [Abelian A] [Abelian B] [HasDerivedCategory A] [HasDerivedCategory B] [φ.Additive]
  [PreservesFiniteLimits φ] [PreservesFiniteColimits φ] in
private lemma chainS {P Q R T T' : B} {X Y Z : A} (a : P ⟶ Q) (b : Q ⟶ R) (z i : R ⟶ R) (h : R ⟶ T)
    (s : T ⟶ φ.obj Z) (h' : Q ⟶ T') (m : T' ⟶ T) (k : T' ⟶ φ.obj X) (u : X ⟶ Y) (z' i' : Y ⟶ Y)
    (h'' : Y ⟶ X) (s' : X ⟶ Z) (hz : z = 𝟙 R) (hi : i = 𝟙 R) (hz' : z' = 𝟙 Y) (hi' : i' = 𝟙 Y)
    (hn : b ≫ h = h' ≫ m) (hs : k ≫ φ.map s' = m ≫ s) (hu : u ≫ h'' = 𝟙 X) :
    a ≫ b ≫ z ≫ i ≫ h ≫ s =
      a ≫ h' ≫ k ≫ φ.map u ≫ φ.map z' ≫ φ.map i' ≫ φ.map h'' ≫ φ.map s' := by
  subst hz hi hz' hi'
  simp only [CategoryTheory.Functor.map_id, Category.id_comp]
  rw [← φ.map_comp_assoc, hu, CategoryTheory.Functor.map_id, Category.id_comp, hs, reassoc_of% hn]

/-- $H^n$ of $D(\varphi)(M[-n])\cong(\varphi M)[-n]$ -/
theorem _root_.solution (n : ℤ) (M : A) :
    (DerivedCategory.homologyFunctor B n).map ((φ.mapDerivedCategorySingleFunctor n).hom.app M) ≫
        (DerivedCategory.singleFunctorCompHomologyFunctorIso B n).hom.app (φ.obj M) =
      (dHN φ n).hom.app ((DerivedCategory.singleFunctor A n).obj M) ≫
        φ.map ((DerivedCategory.singleFunctorCompHomologyFunctorIso A n).hom.app M) := by
  rw [mapDerivedCategorySingleFunctor_hom_app]
  erw [derivedHomologyNatIso_hom_Q φ n ((HomologicalComplex.single A (.up ℤ) n).obj M)]
  simp only [DerivedCategory.singleFunctorCompHomologyFunctorIso, Iso.trans_hom, NatTrans.comp_app,
    Functor.isoWhiskerRight_hom, Functor.whiskerRight_app, Functor.associator_hom_app,
    Functor.isoWhiskerLeft_hom, Functor.whiskerLeft_app, Functor.mapIso_hom,
    HomologicalComplex.homologyFunctorSingleIso_hom_app, Functor.map_comp, Category.assoc]
  have hn := (DerivedCategory.homologyFunctorFactors B n).hom.naturality
    ((HomologicalComplex.singleMapHomologicalComplex φ (.up ℤ) n).hom.app M)
  simp only [Functor.comp_map] at hn
  have hs := cochainHomologyNatIso_single φ n M
  have hzB : (DerivedCategory.homologyFunctor B n).map
      (((SingleFunctors.evaluation B (DerivedCategory B) n).map
        (DerivedCategory.singleFunctorsPostcompQIso B).hom).app (φ.obj M)) = 𝟙 _ := by
    have : ((SingleFunctors.evaluation B (DerivedCategory B) n).map
        (DerivedCategory.singleFunctorsPostcompQIso B).hom).app (φ.obj M) = 𝟙 _ :=
      congr_app (DerivedCategory.singleFunctorsPostcompQIso_hom_hom B n) (φ.obj M)
    rw [this]
    exact CategoryTheory.Functor.map_id _ _
  have hzA : (DerivedCategory.homologyFunctor A n).map
      (((SingleFunctors.evaluation A (DerivedCategory A) n).map
        (DerivedCategory.singleFunctorsPostcompQIso A).hom).app M) = 𝟙 _ := by
    have : ((SingleFunctors.evaluation A (DerivedCategory A) n).map
        (DerivedCategory.singleFunctorsPostcompQIso A).hom).app M = 𝟙 _ :=
      congr_app (DerivedCategory.singleFunctorsPostcompQIso_hom_hom A n) M
    rw [this]
    exact CategoryTheory.Functor.map_id _ _
  exact chainS φ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hzB rfl hzA rfl hn hs
    (Iso.inv_hom_id_app (DerivedCategory.homologyFunctorFactors A n) _)

end DerivedSingle

section Plus

variable {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]
  [HasDerivedCategory A] [HasDerivedCategory B]


variable {D : Type*} [Category* D]

end Plus

end WeilConjectures.Homological
end

end
