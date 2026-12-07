-- Prove2me | solution 1 for WeilConjectures.Homological.exactPlusHomologyNatIso_hom_app_Q
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T21:51:22.334673+00:00
-- url     : https://prove2.me/submissions/1639b9ad-1d08-4e63-8477-3f16f95de5ad

import Mathlib
import Definitions.hex_b8.hex_6f.Def_WeilConjectures_PoincareDuality_TraceFKExactHomologyNat
import Theorems.hex_e8.hex_e1.Thm_WeilConjectures_TraceFormula_Additivity_pullQIso_eq_mapPlusQIso
import Theorems.hex_0a.hex_47.Thm_WeilConjectures_Homological_cochainPlusHomologyNatIsoReadback_hom_app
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
# Solution of `WeilConjectures.Homological.exactPlusHomologyNatIso_hom_app_Q`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits DerivedCategory
open WeilConjectures.TraceFormula.Additivity
open WeilConjectures.TraceFormula.Proj (plusQIso)
open WeilConjectures.PoincareDuality.TraceFK (exactPlusHomologyNatIso cochainPlusHomologyNatIsoReadback)

namespace WeilConjectures.Homological

section Homologie

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
  [HasDerivedCategory C] [HasDerivedCategory D]
  (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]

open private WeilConjectures.PoincareDuality.TraceFK.derivedHomologyNatIso WeilConjectures.PoincareDuality.TraceFK.cochainHomologyNatIso from Definitions.hex_b8.hex_6f.Def_WeilConjectures_PoincareDuality_TraceFKExactHomologyNat

/-- Exact functors commute with cohomology on the image of a complex -/
theorem _root_.solution (K : CochainComplex.Plus C) (n : ℤ) :
    (exactPlusHomologyNatIso F n).hom.app (DerivedCategory.Plus.Q.obj K) ≫
        F.map ((cochainPlusHomologyNatIsoReadback C n).hom.app K) =
      (DerivedCategory.Plus.homologyFunctor D n).map (pullQIso F K).hom ≫
        (cochainPlusHomologyNatIsoReadback D n).hom.app (F.mapCochainComplexPlus.obj K) ≫
          ((K.obj.sc n).mapHomologyIso F).hom := by
  have hQ : ∀ L : CochainComplex C ℤ,
      (WeilConjectures.PoincareDuality.TraceFK.derivedHomologyNatIso F n).hom.app
          (DerivedCategory.Q.obj L) =
        (DerivedCategory.homologyFunctor D n).map (F.mapDerivedCategoryFactors.hom.app L) ≫
          (DerivedCategory.homologyFunctorFactors D n).hom.app ((F.mapHomologicalComplex _).obj L) ≫
            ((L.sc n).mapHomologyIso F).hom ≫
              F.map ((DerivedCategory.homologyFunctorFactors C n).inv.app L) := by
    intro L
    unfold WeilConjectures.PoincareDuality.TraceFK.derivedHomologyNatIso
    refine (NatTrans.congr_app ((Localization.fullyFaithfulWhiskeringLeft
      (DerivedCategory.Q : CochainComplex C ℤ ⥤ DerivedCategory C)
      (HomologicalComplex.quasiIso C (.up ℤ)) D).map_preimage _) L).trans ?_
    simp only [WeilConjectures.PoincareDuality.TraceFK.cochainHomologyNatIso, Iso.trans_hom, NatTrans.comp_app,
      Functor.associator_hom_app, Functor.associator_inv_app, Functor.isoWhiskerRight_hom,
      Functor.isoWhiskerLeft_hom, Functor.whiskerRight_app, Functor.whiskerLeft_app, Iso.symm_hom,
      HomologicalComplex.homologyFunctorIso, ShortComplex.homologyFunctorIso,
      NatIso.ofComponents_hom_app, Iso.refl_hom, Iso.refl_inv, NatTrans.id_app,
      Category.id_comp, Category.comp_id]
    erw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id]
    repeat erw [Category.id_comp]
    erw [Category.comp_id]
  have hE : (exactPlusHomologyNatIso F n).hom.app (DerivedCategory.Plus.Q.obj K) =
      (WeilConjectures.PoincareDuality.TraceFK.derivedHomologyNatIso F n).hom.app
        (DerivedCategory.Plus.ι.obj (DerivedCategory.Plus.Q.obj K)) := by
    simp only [exactPlusHomologyNatIso, Iso.trans_hom, NatTrans.comp_app,
      Functor.associator_hom_app, Functor.associator_inv_app, Functor.isoWhiskerRight_hom,
      Functor.isoWhiskerLeft_hom, Functor.whiskerRight_app, Functor.whiskerLeft_app, Iso.symm_hom,
      pullPlusιIso, ObjectProperty.liftCompιIso, Iso.refl_hom, NatTrans.id_app,
      Category.id_comp, Category.comp_id]
    erw [CategoryTheory.Functor.map_id]
    repeat erw [Category.id_comp]
  have hN : (WeilConjectures.PoincareDuality.TraceFK.derivedHomologyNatIso F n).hom.app
        (DerivedCategory.Plus.ι.obj (DerivedCategory.Plus.Q.obj K)) =
      (DerivedCategory.homologyFunctor D n).map (F.mapDerivedCategory.map (plusQIso K).hom) ≫
        (WeilConjectures.PoincareDuality.TraceFK.derivedHomologyNatIso F n).hom.app
          (DerivedCategory.Q.obj K.obj) ≫
          F.map ((DerivedCategory.homologyFunctor C n).map (plusQIso K).inv) := by
    have h := (WeilConjectures.PoincareDuality.TraceFK.derivedHomologyNatIso F n).hom.naturality
      (plusQIso K).hom
    simp only [Functor.comp_map] at h
    rw [reassoc_of% h, ← F.map_comp, ← Functor.map_comp, Iso.hom_inv_id,
      CategoryTheory.Functor.map_id, F.map_id, Category.comp_id]
  have hp : DerivedCategory.Plus.ι.map (pullQIso F K).hom ≫
        (plusQIso (F.mapCochainComplexPlus.obj K)).hom =
      F.mapDerivedCategory.map (plusQIso K).hom ≫ F.mapDerivedCategoryFactors.hom.app K.obj := by
    rw [pullQIso_eq_mapPlusQIso]
    simp only [mapPlusQIso, Functor.preimageIso_hom, Functor.map_preimage,
      Iso.trans_hom, Functor.mapIso_hom, Iso.app_hom, Iso.symm_hom,
      Category.assoc, Iso.inv_hom_id, Category.comp_id]
  have hR : (DerivedCategory.Plus.homologyFunctor D n).map (pullQIso F K).hom ≫
        (cochainPlusHomologyNatIsoReadback D n).hom.app (F.mapCochainComplexPlus.obj K) =
      (DerivedCategory.homologyFunctor D n).map (F.mapDerivedCategory.map (plusQIso K).hom) ≫
        (DerivedCategory.homologyFunctor D n).map (F.mapDerivedCategoryFactors.hom.app K.obj) ≫
          (DerivedCategory.homologyFunctorFactors D n).hom.app
            ((F.mapHomologicalComplex _).obj K.obj) := by
    rw [cochainPlusHomologyNatIsoReadback_hom_app]
    change (DerivedCategory.homologyFunctor D n).map
        (DerivedCategory.Plus.ι.map (pullQIso F K).hom) ≫ _ = _
    rw [← Functor.map_comp_assoc, hp, Functor.map_comp, Category.assoc]
    rfl
  have hL : (exactPlusHomologyNatIso F n).hom.app (DerivedCategory.Plus.Q.obj K) ≫
        F.map ((cochainPlusHomologyNatIsoReadback C n).hom.app K) =
      (DerivedCategory.homologyFunctor D n).map (F.mapDerivedCategory.map (plusQIso K).hom) ≫
        (WeilConjectures.PoincareDuality.TraceFK.derivedHomologyNatIso F n).hom.app
          (DerivedCategory.Q.obj K.obj) ≫
          F.map ((DerivedCategory.homologyFunctorFactors C n).hom.app K.obj) := by
    rw [hE, hN, cochainPlusHomologyNatIsoReadback_hom_app, Category.assoc, Category.assoc,
      ← F.map_comp, ← Category.assoc ((DerivedCategory.homologyFunctor C n).map (plusQIso K).inv),
      ← Functor.map_comp, Iso.inv_hom_id, CategoryTheory.Functor.map_id, Category.id_comp]
  rw [hL, reassoc_of% hR, hQ]
  simp only [Category.assoc]
  have hI := (F.mapIso ((DerivedCategory.homologyFunctorFactors C n).app K.obj)).inv_hom_id
  simp only [Functor.mapIso_inv, Functor.mapIso_hom, Iso.app_inv, Iso.app_hom] at hI
  rw [hI]
  erw [Category.comp_id]

end Homologie

section Resolution

variable {A B C D : Type*}
  [Category* A]
  [Category* B]
  [Category* C]
  [Category* D]
  [Abelian A]
  [Abelian B]
  [Abelian C]
  [Abelian D]
  [HasDerivedCategory A]
  [HasDerivedCategory B]
  [HasDerivedCategory C]
  [HasDerivedCategory D]
  [EnoughInjectives A]
  [EnoughInjectives B]
  [EnoughInjectives D]
  {L₁ : A ⥤ B}
  {R₁ : B ⥤ A}
  {L₂ : C ⥤ D}
  {R₂ : D ⥤ C}
  {P : A ⥤ C}
  {P' : B ⥤ D}
  [L₁.Additive]
  [R₁.Additive]
  [L₂.Additive]
  [R₂.Additive]
  [P.Additive]
  [P'.Additive]
  [PreservesFiniteLimits L₁]
  [PreservesFiniteColimits L₁]
  [PreservesFiniteLimits L₂]
  [PreservesFiniteColimits L₂]
  [R₁.PreservesInjectiveObjects]
  [P'.PreservesInjectiveObjects]

end Resolution

end WeilConjectures.Homological
end

end
