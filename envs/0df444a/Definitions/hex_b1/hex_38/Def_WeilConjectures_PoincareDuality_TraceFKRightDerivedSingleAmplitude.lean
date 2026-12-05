-- Prove2me | Definitions.hex_b1.hex_38.Def_WeilConjectures_PoincareDuality_TraceFKRightDerivedSingleAmplitude
-- name    : WeilConjectures_PoincareDuality_TraceFKRightDerivedSingleAmplitude
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-03T07:34:18.141696+00:00
-- url     : https://prove2.me/theorems/b1382d88-dfee-58d2-b2b7-a66ac2cb5079
-- title:
--   Derived functors of shifted single objects
-- statement:
--   `rightDerivedSingleShift`: $H^q(RF(X[-i]))\cong H^{q-i}(RF(X[0]))$.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_d7.hex_eb.Def_WeilConjectures_TraceFormula_GlueCtfLineDevissage

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Derived functors of shifted single objects -/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian DerivedCategory
open WeilConjectures.TraceFormula.Glue (homologyRfShiftIso)

namespace WeilConjectures.PoincareDuality.TraceFK

variable {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]
  [HasDerivedCategory A] [HasDerivedCategory B] [EnoughInjectives A]
  (F : A ⥤ B) [F.Additive]

set_option backward.isDefEq.respectTransparency.types false in
/-- `H^q(RF(X[-i])) ≅ H^{q-i}(RF(X[0]))`. -/
private def rightDerivedSingleShift (X : A) (i q : ℤ) :
    (DerivedCategory.Plus.homologyFunctor B q).obj
        (F.rightDerivedFunctorPlus.obj ((DerivedCategory.Plus.singleFunctor A i).obj X)) ≅
      (DerivedCategory.Plus.homologyFunctor B (q + 1)).obj
        (F.rightDerivedFunctorPlus.obj ((DerivedCategory.Plus.singleFunctor A (i + 1)).obj X)) :=
  (DerivedCategory.Plus.homologyFunctor B q).mapIso
    (F.rightDerivedFunctorPlus.mapIso
      ((((DerivedCategory.Plus.singleFunctors A).shiftIso 1 i (i + 1) (by omega)).app X).symm)) ≪≫
    homologyRfShiftIso F _ q

end WeilConjectures.PoincareDuality.TraceFK


