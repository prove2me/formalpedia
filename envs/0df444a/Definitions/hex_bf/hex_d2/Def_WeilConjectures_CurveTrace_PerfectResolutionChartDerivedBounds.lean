-- Prove2me | Definitions.hex_bf.hex_d2.Def_WeilConjectures_CurveTrace_PerfectResolutionChartDerivedBounds
-- name    : WeilConjectures_CurveTrace_PerfectResolutionChartDerivedBounds
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-03T03:08:44.064027+00:00
-- url     : https://prove2.me/theorems/bfd21732-3b19-5cb9-86e5-d29a5bfcd5e5
-- title:
--   Stalks of objects of the derived category of $\mathbb Z/n$-module sheaves
-- statement:
--   Representatives of bounded-above objects are bounded above (instance); `derivedPointFunctor n Φ`: the stalk at a point on derived categories; `derivedPointRepresentativeIso`: computed on a representative; it preserves boundedness above (instance).
-- source:
--   Auxiliary constructions of this formalization, no specific source. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_8e.hex_eb.Def_WeilConjectures_CurveTrace_PerfectProjectiveCoeffTorIntrinsic
import Definitions.hex_55.hex_80.Def_WeilConjectures_CurveTrace_PerfectResolutionChartDerivedRepresentative

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Stalks of objects of the derived category of $\mathbb Z/n$-module sheaves -/

noncomputable section
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
namespace WeilConjectures.CurveTrace.ResolutionChart
open CoefficientComplex.Coefficients HomologicalComplex
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {X : Scheme.{0}} (n : ℕ)
attribute [local instance] WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.hasDerivedCategorySheaves
attribute [local instance] WeilConjectures.Etale.hasDerivedCategoryModuleCat
local instance derivedBoundsStalkAdditive
    (Φ : GrothendieckTopology.Point.{0} (smallEtaleSiteTopology X)) :
    (Φ.sheafFiber (A := ModuleCat.{1} (ZMod n))).Additive :=
  Functor.additive_of_preserves_binary_products _

/-- A representative of a bounded-above object is bounded above. Registered as an instance. -/
instance derivedRepresentative_isLE (K : DerivedCategory (Sheaves X n))
    (bound : ℤ) [K.IsLE bound] : (derivedRepresentative K).IsLE bound := by
  rw [CochainComplex.isLE_iff]
  intro i hi
  rw [exactAt_iff_isZero_homology]
  exact (DerivedCategory.isZero_of_isLE K bound i hi).of_iso
    (derivedRepresentativeHomologyIso K i)

/-- The stalk functor at a point on derived categories. -/
def derivedPointFunctor (Φ : GrothendieckTopology.Point.{0} (smallEtaleSiteTopology X)) :
    DerivedCategory (Sheaves X n) ⥤ DerivedCategory (ModuleCat.{1} (ZMod n)) :=
  (Φ.sheafFiber (A := ModuleCat.{1} (ZMod n))).mapDerivedCategory

/-- The derived stalk computed on a representative. -/
def derivedPointRepresentativeIso
    (Φ : GrothendieckTopology.Point.{0} (smallEtaleSiteTopology X))
    (K : DerivedCategory (Sheaves X n)) :
    (derivedPointFunctor n Φ).obj K ≅ DerivedCategory.Q.obj
      (((Φ.sheafFiber (A := ModuleCat.{1} (ZMod n))).mapHomologicalComplex (.up ℤ)).obj
        (derivedRepresentative K)) :=
  (derivedPointFunctor n Φ).mapIso (derivedRepresentativeIso K).symm ≪≫
    ((Φ.sheafFiber (A := ModuleCat.{1} (ZMod n))).mapDerivedCategoryFactors.app
      (derivedRepresentative K))

/-- Derived stalks preserve boundedness above. Registered as an instance. -/
instance derivedPoint_isLE
    (Φ : GrothendieckTopology.Point.{0} (smallEtaleSiteTopology X))
    (K : DerivedCategory (Sheaves X n)) (bound : ℤ) [K.IsLE bound] :
    ((derivedPointFunctor n Φ).obj K).IsLE bound := by
  let C := derivedRepresentative K
  let G := Φ.sheafFiber (A := ModuleCat.{1} (ZMod n))
  let D : CochainComplex (ModuleCat.{1} (ZMod n)) ℤ :=
    (G.mapHomologicalComplex (.up ℤ)).obj C
  letI : C.IsLE bound := derivedRepresentative_isLE n K bound
  letI : D.IsLE bound := ProjectiveCoeff.Tor.stalk_complex_isLE n Φ C bound
  let e : (derivedPointFunctor n Φ).obj K ≅ DerivedCategory.Q.obj D :=
    derivedPointRepresentativeIso n Φ K
  rw [DerivedCategory.isLE_iff]
  intro i hi
  exact (DerivedCategory.isZero_of_isLE (DerivedCategory.Q.obj D) bound i hi).of_iso
    ((DerivedCategory.homologyFunctor (ModuleCat.{1} (ZMod n)) i).mapIso e)

end WeilConjectures.CurveTrace.ResolutionChart


