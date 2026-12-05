-- Prove2me | Definitions.hex_db.hex_52.Def_WeilConjectures_CurveTrace_TracePullbackHomotopyPlus
-- name    : WeilConjectures_CurveTrace_TracePullbackHomotopyPlus
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-03T03:34:17.357554+00:00
-- url     : https://prove2.me/theorems/db52b0d3-9df9-5041-9956-1876a2403117
-- title:
--   Pullback on homotopy and derived categories
-- statement:
--   `pullbackPlusHomotopyIso f`: for an isomorphism $f$, pullback commutes with the localization from the bounded-below homotopy category to the derived category.
-- source:
--   Auxiliary constructions of this formalization, no specific source. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_4d.hex_91.Def_WeilConjectures_CurveTrace_PerfectParallelFiniteTorComplexExactDerivedPlus
import Definitions.hex_1a.hex_d6.Def_WeilConjectures_CurveTrace_TracePullbackEquivalence

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Pullback on homotopy and derived categories -/

noncomputable section
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
namespace WeilConjectures.CurveTrace.CompactFrobenius
open CoefficientComplex CoefficientComplex.Coefficients FrameClass.DerivedLocal
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable (n : ℕ) {X Y : Scheme.{0}} (f : X ⟶ Y) [IsIso f]
attribute [local instance] WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.hasDerivedCategorySheaves
attribute [local instance] WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.hasDerivedCategorySheaves

/-- Pullback commutes with localization on bounded-below complexes. -/
def pullbackPlusHomotopyIso :
    (coefficientPullback n f).mapHomotopyCategoryPlus ⋙ DerivedCategory.Plus.Qh ≅
      DerivedCategory.Plus.Qh ⋙ exactDerivedPlusFunctor (coefficientPullback n f) :=
  NatIso.ofComponents
    (fun K => DerivedCategory.Plus.ι.preimageIso
      ((coefficientPullback n f).mapDerivedCategoryFactorsh.app K.obj).symm)
    (by
      intro K L u
      apply DerivedCategory.Plus.ι.map_injective
      simp only [Functor.map_comp, Functor.preimageIso_hom, Functor.map_preimage,
        Iso.symm_hom, Iso.app_inv]
      exact (coefficientPullback n f).mapDerivedCategoryFactorsh.inv.naturality u.hom)

end WeilConjectures.CurveTrace.CompactFrobenius


