-- Prove2me | Definitions.hex_19.hex_0e.Def_WeilConjectures_CurveTrace_PerfectFiniteTorComplexNativeOriginalComparison
-- name    : WeilConjectures_CurveTrace_PerfectFiniteTorComplexNativeOriginalComparison
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-03T05:01:42.187146+00:00
-- url     : https://prove2.me/theorems/190ec007-6e15-5b1f-bd6f-7b40dfb06185
-- title:
--   The total Godement resolution of a complex of $\mathbb Z/n$-module sheaves
-- statement:
--   For a bounded-below complex $P$ of $\mathbb Z/n$-module sheaves: `nativeTotalUnit`, `nativeTotalUnitPlus`: the map to the total complex of its Godement double complex, a quasi-isomorphism; `nativeTotalUnitDerivedIso`: the same in the derived category; `nativeComplexTotalDerivedIso`: $R\Gamma(X,P)$ is global sections of the total complex.
-- source:
--   SGA 4, tome 3 (M. Artin, A. Grothendieck, J.-L. Verdier, reedition), Exposé XVII, 4.2.9: Godement resolution of a complex, the simple complex associated with the double complex $C^*L$, p. 214 of the PDF. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_5c.hex_48.Def_WeilConjectures_CurveTrace_PerfectAcyclicComplexComparison
import Definitions.hex_7e.hex_d3.Def_WeilConjectures_CurveTrace_PerfectFiniteTorComplexNativeTotalComparison
import Definitions.hex_ea.hex_a8.Def_WeilConjectures_CurveTrace_PerfectFiniteTorComplexSingleColumn

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # The total Godement resolution of a complex of $\mathbb Z/n$-module sheaves -/

noncomputable section
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits HomologicalComplex AlgebraicGeometry FiniteFields.Etale
namespace WeilConjectures.CurveTrace.CoefficientComplex
open Coefficients
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable (X : Scheme.{0}) (n : ℕ)
attribute [local instance] WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.hasDerivedCategorySheaves
attribute [local instance] WeilConjectures.Etale.hasDerivedCategoryModuleCat

/-- A bounded-below complex stays bounded below as an `n`-torsion complex. Registered as an instance. -/
instance nativeOriginalComparison_toStrict_strictlyGE
    (P : CochainComplex (Sheaves X n) ℤ) (a : ℤ) [P.IsStrictlyGE a] :
    CochainComplex.IsStrictlyGE ((toStrictComplex X n).obj P).obj a := by
  change CochainComplex.IsStrictlyGE
    (((forgetFunctor X n).mapHomologicalComplex (.up ℤ)).obj P) a
  infer_instance

/-- The map from a complex to its total Godement resolution. -/
def nativeTotalUnit (P : CochainComplex (Sheaves X n) ℤ) :
    P ⟶ nativeSheafTotal X n ((toStrictComplex X n).obj P) :=
  ((forgetFunctor X n).mapHomologicalComplex (.up ℤ)).preimage
    (sheafTotalUnit X ((toStrictComplex X n).obj P).obj ≫
      (nativeSheafTotalForgetIso X n ((toStrictComplex X n).obj P)).inv)

theorem nativeTotalUnit_forget (P : CochainComplex (Sheaves X n) ℤ) :
    ((forgetFunctor X n).mapHomologicalComplex (.up ℤ)).map (nativeTotalUnit X n P) =
      sheafTotalUnit X ((toStrictComplex X n).obj P).obj ≫
        (nativeSheafTotalForgetIso X n ((toStrictComplex X n).obj P)).inv :=
  ((forgetFunctor X n).mapHomologicalComplex (.up ℤ)).map_preimage _

theorem nativeTotalUnit_quasiIso (P : CochainComplex (Sheaves X n) ℤ)
    (a : ℤ) [P.IsStrictlyGE a] : QuasiIso (nativeTotalUnit X n P) := by
  apply (forget_quasiIso_iff X n (nativeTotalUnit X n P)).1
  rw [nativeTotalUnit_forget]
  letI := sheafTotalUnit_quasiIso X ((toStrictComplex X n).obj P).obj a
  exact _root_.quasiIso_comp _ _

variable (P : CochainComplex.Plus (Sheaves X n)) (a : ℤ) [P.obj.IsStrictlyGE a]

/-- The same map as bounded-below complexes. -/
def nativeTotalUnitPlus : P ⟶ nativeSheafTotalPlus X n ((toStrictComplex X n).obj P.obj) a :=
  ObjectProperty.homMk (nativeTotalUnit X n P.obj)

/-- A complex and its total Godement resolution agree in the derived category. -/
def nativeTotalUnitDerivedIso : DerivedCategory.Plus.Q.obj P ≅
    DerivedCategory.Plus.Q.obj (nativeSheafTotalPlus X n ((toStrictComplex X n).obj P.obj) a) := by
  letI : QuasiIso (nativeTotalUnitPlus X n P a).hom := nativeTotalUnit_quasiIso X n P.obj a
  let q := DerivedCategory.Plus.Qh.map
    ((HomotopyCategory.Plus.quotient _).map (nativeTotalUnitPlus X n P a))
  letI : IsIso q := Localization.inverts _ (HomotopyCategory.Plus.quasiIso _) _
    (HomotopyCategory.Plus.quotient_map_mem_quasiIso (nativeTotalUnitPlus X n P a))
  exact asIso q

/-- Derived global sections as global sections of the total Godement resolution. -/
def nativeComplexTotalDerivedIso :
    DerivedCategory.Plus.ι.obj ((nativeDerivedGlobalSections X n).obj
      (DerivedCategory.Plus.Q.obj P)) ≅
        DerivedCategory.Q.obj (lambdaTotal X n ((toStrictComplex X n).obj P.obj)) := by
  let C := (toStrictComplex X n).obj P.obj
  let N := nativeSheafTotalPlus X n C a
  letI : IsIso ((nativeSections X n).rightDerivedFunctorPlusUnit.app
      ((HomotopyCategory.Plus.quotient _).obj N)) :=
    nativeSheafTotal_derivedUnit_isIso X n C a
  exact DerivedCategory.Plus.ι.mapIso
      ((nativeDerivedGlobalSections X n).mapIso (nativeTotalUnitDerivedIso X n P a) ≪≫
        DerivedResolution.acyclicComplexIso (nativeSections X n) N) ≪≫
    (DerivedCategory.quotientCompQhIso (ModuleCat.{1} (ZMod n))).app
      (((nativeSections X n).mapHomologicalComplex (.up ℤ)).obj N.obj) ≪≫
    DerivedCategory.Q.mapIso (nativeResolvedSectionsIso X n C a)

end WeilConjectures.CurveTrace.CoefficientComplex


