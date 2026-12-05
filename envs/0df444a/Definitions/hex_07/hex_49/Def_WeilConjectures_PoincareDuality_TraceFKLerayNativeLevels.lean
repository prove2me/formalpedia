-- Prove2me | Definitions.hex_07.hex_49.Def_WeilConjectures_PoincareDuality_TraceFKLerayNativeLevels
-- name    : WeilConjectures_PoincareDuality_TraceFKLerayNativeLevels
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-03T10:53:15.689042+00:00
-- url     : https://prove2.me/theorems/0749e3b4-9453-5159-807b-b1604abf6f3a
-- title:
--   Derived and native compactly supported higher direct images
-- statement:
--   `shriekHigherNatIso`: $H^n(Rp_*j_!G[0])\cong R^np_!G$ (the native definition).
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_e1.hex_02.Def_WeilConjectures_PoincareDuality_TraceFKDerivedPlusRightDerivedNat
import Definitions.hex_19.hex_fa.Def_WeilConjectures_PoincareDuality_TraceFKHigherDirectImageRightDerivedNat
import Definitions.hex_5b.hex_82.Def_WeilConjectures_PoincareDuality_TraceFKLerayConstantLevelsNat

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Derived and native compactly supported higher direct images -/

noncomputable section

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale DerivedCategory
open WeilConjectures.Etale
open WeilConjectures.TraceFormula.Additivity (mapPlus)
open WeilConjectures.TraceFormula.Proj (derivedPush)

namespace WeilConjectures.PoincareDuality.TraceFK

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale

local instance preservesFiniteLimitsShriekLerayNativeLevels {X P : Scheme.{0}} (j : X ⟶ P) [IsOpenImmersion j] :
    PreservesFiniteLimits (shriek j) := RfShriek.preservesFiniteLimits_shriek j

set_option backward.isDefEq.respectTransparency.types false in

/-- `Hⁿ(Rp_* j_! G[0])` is the native `Rⁿp_! G`. -/
def shriekHigherNatIso {X P S : Scheme.{0}} (j : X ⟶ P) [IsOpenImmersion j]
    (p : P ⟶ S) (n : ℕ) :
    derivedShriekHigher j p (n : ℤ) ≅ RfShriek.higher j p n := by
  let A := DerivedCategory.Plus.singleFunctor (SmallEtaleAbelianSheaf X) 0
  let B := mapPlus (shriek j)
  let C := derivedPush p
  let H := DerivedCategory.Plus.homologyFunctor (SmallEtaleAbelianSheaf S) (n : ℤ)
  exact Functor.isoWhiskerLeft A (Functor.associator B C H) ≪≫
    (Functor.associator A B (C ⋙ H)).symm ≪≫
    Functor.isoWhiskerRight (exactPlusSingleNatIso (shriek j) 0) (C ⋙ H) ≪≫
    Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft (shriek j)
      (rightDerivedPlusReadNatIso (smallEtalePushforward p) n ≪≫
        (higherDirectImageRightDerivedNatIso p n).symm)

end WeilConjectures.PoincareDuality.TraceFK


