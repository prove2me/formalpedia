-- Prove2me | Definitions.hex_37.hex_9c.Def_WeilConjectures_CurveTrace_PerfectFiniteTorComplexNativeAcyclicUnit
-- name    : WeilConjectures_CurveTrace_PerfectFiniteTorComplexNativeAcyclicUnit
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T21:45:38.383497+00:00
-- url     : https://prove2.me/theorems/379c5934-d44c-58af-8148-90cc24190de3
-- title:
--   Acyclic resolutions compute derived sections of $\mathbb Z/n$-module sheaves
-- statement:
--   A functor whose composite with a conservative exact functor sends a map to a quasi-isomorphism does so itself; hence a quasi-isomorphism of bounded-below complexes of $\mathbb Z/n$-module sheaves with acyclic underlying terms induces a quasi-isomorphism on global sections, and such complexes compute derived global sections.
-- source:
--   Auxiliary lemma of this formalization, no specific source. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_fc.hex_84.Def_WeilConjectures_CurveTrace_PerfectFiniteTorComplexNativeAcyclic
import Definitions.hex_85.hex_1d.Def_WeilConjectures_CurveTrace_PerfectFiniteTorComplexNativeSections

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Acyclic resolutions compute derived sections of $\mathbb Z/n$-module sheaves -/

noncomputable section
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits HomologicalComplex AlgebraicGeometry FiniteFields.Etale
open CategoryTheory.Abelian WeilConjectures.Etale
namespace WeilConjectures.CurveTrace.CoefficientComplex
open Coefficients
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable (X : Scheme.{0}) (n : ℕ)
attribute [local instance] WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.hasDerivedCategorySheaves
attribute [local instance] WeilConjectures.Etale.hasDerivedCategoryModuleCat

theorem quasiIso_map_of_coefficient_iso
    {C D E : Type*} [Category* C] [Category* D] [Category* E]
    [Abelian C] [Abelian D] [Abelian E]
    (F : C ⥤ D) (U : D ⥤ E) (H : C ⥤ E)
    [F.Additive] [U.Additive] [H.Additive] [U.PreservesHomology] [U.ReflectsIsomorphisms]
    (e : F ⋙ U ≅ H) {K L : CochainComplex C ℤ} (f : K ⟶ L)
    [QuasiIso ((H.mapHomologicalComplex (.up ℤ)).map f)] :
    QuasiIso ((F.mapHomologicalComplex (.up ℤ)).map f) := by
  let eC := Functor.mapHomologicalComplexCompIso e (.up ℤ)
  have he := eC.hom.naturality f
  change (U.mapHomologicalComplex (.up ℤ)).map ((F.mapHomologicalComplex (.up ℤ)).map f) ≫
      (eC.app L).hom = (eC.app K).hom ≫ (H.mapHomologicalComplex (.up ℤ)).map f at he
  letI : QuasiIso (eC.app K).hom := quasiIso_of_isIso _
  letI : QuasiIso ((U.mapHomologicalComplex (.up ℤ)).map
      ((F.mapHomologicalComplex (.up ℤ)).map f) ≫ (eC.app L).hom) := by
    rw [he]
    exact _root_.quasiIso_comp _ _
  letI : QuasiIso ((U.mapHomologicalComplex (.up ℤ)).map
      ((F.mapHomologicalComplex (.up ℤ)).map f)) := quasiIso_of_comp_right _ (eC.app L).hom
  exact (quasiIso_map_iff_of_preservesHomology
    ((F.mapHomologicalComplex (.up ℤ)).map f) U).1 inferInstance

theorem nativeSections_quasiIso_of_underlying_acyclic
    {K L : CochainComplex (Sheaves X n) ℤ} (f : K ⟶ L) [QuasiIso f]
    (a : ℤ) [K.IsStrictlyGE a] [L.IsStrictlyGE a]
    (hK : ∀ q, IsExtAcyclic (Godement.integralSheaf X) ((forgetFunctor X n).obj (K.X q)))
    (hL : ∀ q, IsExtAcyclic (Godement.integralSheaf X) ((forgetFunctor X n).obj (L.X q))) :
    QuasiIso (((nativeSections X n).mapHomologicalComplex (.up ℤ)).map f) := by
  let V := forgetFunctor X n
  let S := CompactSupportModel.sectionsFunctor (X := X)
  letI : QuasiIso ((V.mapHomologicalComplex (.up ℤ)).map f) := inferInstance
  letI : QuasiIso (((V ⋙ S).mapHomologicalComplex (.up ℤ)).map f) :=
    quasiIso_map_preadditiveCoyoneda (Godement.integralSheaf X)
      ((V.mapHomologicalComplex (.up ℤ)).map f) a hK hL
  exact quasiIso_map_of_coefficient_iso (nativeSections X n)
    (forget₂ (ModuleCat.{1} (ZMod n)) Ab.{1}) (V ⋙ S)
    (nativeSectionsForgetToHomIso X n) f

theorem nativeSections_unit_isIso_of_underlying_acyclic
    (K : CochainComplex.Plus (Sheaves X n)) (a : ℤ) [K.obj.IsStrictlyGE a]
    (hK : ∀ q, IsExtAcyclic (Godement.integralSheaf X)
      ((forgetFunctor X n).obj (K.obj.X q))) :
    IsIso ((nativeSections X n).rightDerivedFunctorPlusUnit.app
      ((HomotopyCategory.Plus.quotient _).obj K)) := by
  obtain ⟨L, _, i, hi⟩ := CochainComplex.Plus.exists_quasiIso_injective K a
  letI : QuasiIso i.hom := (HomologicalComplex.mem_quasiIso_iff _).1 hi
  letI : (((InjectiveObject.ι _).mapCochainComplexPlus.obj L).obj).IsStrictlyGE a := by
    change CochainComplex.IsStrictlyGE
      (((InjectiveObject.ι _).mapHomologicalComplex _).obj L.obj) a
    infer_instance
  letI (q : ℤ) : Injective (((InjectiveObject.ι _).mapCochainComplexPlus.obj L).obj.X q) :=
    (L.obj.X q).2
  letI : QuasiIso (((nativeSections X n).mapHomologicalComplex (.up ℤ)).map i.hom) :=
    nativeSections_quasiIso_of_underlying_acyclic X n i.hom a hK
      (fun q => underlyingNativeInjective_acyclic X n _)
  exact (nativeSections X n).isIso_rightDerivedFunctorPlusUnit_app_quotient_obj i

end WeilConjectures.CurveTrace.CoefficientComplex


