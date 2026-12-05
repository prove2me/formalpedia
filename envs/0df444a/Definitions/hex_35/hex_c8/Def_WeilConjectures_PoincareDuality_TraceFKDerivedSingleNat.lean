-- Prove2me | Definitions.hex_35.hex_c8.Def_WeilConjectures_PoincareDuality_TraceFKDerivedSingleNat
-- name    : WeilConjectures_PoincareDuality_TraceFKDerivedSingleNat
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-03T07:38:51.466756+00:00
-- url     : https://prove2.me/theorems/35c8356e-d0bc-5462-b000-28d4edbcd5f6
-- title:
--   Derived functors of shifted single complexes
-- statement:
--   `rightDerivedSingleHomologyNatIso i q`: $H^q(RF(G[-i]))\cong R^{q-i}F(G)$.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_b1.hex_38.Def_WeilConjectures_PoincareDuality_TraceFKRightDerivedSingleAmplitude

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Derived functors of shifted single complexes -/

noncomputable section

open CategoryTheory CategoryTheory.Abelian DerivedCategory
open WeilConjectures.TraceFormula.Additivity (rfShift)

namespace WeilConjectures.PoincareDuality.TraceFK

variable {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]
  [HasDerivedCategory A] [HasDerivedCategory B] [EnoughInjectives A]
  (F : A ⥤ B) [F.Additive]

set_option backward.isDefEq.respectTransparency.types false in
/-- `RF` of a single complex in degree `i`, as a shift. -/
private def rightDerivedSingleShiftNat (i q : ℤ) :
    DerivedCategory.Plus.singleFunctor A i ⋙ F.rightDerivedFunctorPlus ⋙
      DerivedCategory.Plus.homologyFunctor B q ≅
    DerivedCategory.Plus.singleFunctor A (i + 1) ⋙ F.rightDerivedFunctorPlus ⋙
      DerivedCategory.Plus.homologyFunctor B (q + 1) := by
  let R := F.rightDerivedFunctorPlus
  let S := DerivedCategory.Plus.singleFunctor A (i + 1)
  let H := DerivedCategory.Plus.homologyFunctor B q
  let σ := shiftFunctor (DerivedCategory.Plus A) (1 : ℤ)
  letI : IsIso (rfShift F) := NatIso.isIso_of_isIso_app (rfShift F)
  exact Functor.isoWhiskerRight
      ((DerivedCategory.Plus.singleFunctors A).shiftIso 1 i (i + 1) (by omega)).symm
      (R ⋙ H) ≪≫
    Functor.associator S σ (R ⋙ H) ≪≫
    Functor.isoWhiskerLeft S ((Functor.associator σ R H).symm ≪≫
      Functor.isoWhiskerRight (asIso (rfShift F)) H ≪≫
      Functor.associator R (shiftFunctor (DerivedCategory.Plus B) (1 : ℤ)) H ≪≫
      Functor.isoWhiskerLeft R
        ((DerivedCategory.Plus.homologyFunctor B 0).shiftIso (1 : ℤ) q (q + 1) (by omega)))

set_option backward.isDefEq.respectTransparency.types false in

/-- `H^q(RF(G[-i])) ≅ R^{q-i}F(G)`. -/
def rightDerivedSingleHomologyNatIso (i q : ℕ) :
    DerivedCategory.Plus.singleFunctor A (i : ℤ) ⋙ F.rightDerivedFunctorPlus ⋙
      DerivedCategory.Plus.homologyFunctor B ((i : ℤ) + (q : ℤ)) ≅
    DerivedCategory.Plus.singleFunctor A 0 ⋙ F.rightDerivedFunctorPlus ⋙
      DerivedCategory.Plus.homologyFunctor B (q : ℤ) := by
  induction i with
  | zero => simp only [Nat.cast_zero, zero_add]; exact Iso.refl _
  | succ i ih =>
    simpa only [Nat.cast_succ, add_right_comm] using
      (rightDerivedSingleShiftNat F (i : ℤ) ((i : ℤ) + (q : ℤ))).symm ≪≫ ih

end WeilConjectures.PoincareDuality.TraceFK


