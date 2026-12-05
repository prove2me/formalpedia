-- Prove2me | Definitions.hex_07.hex_5a.Def_WeilConjectures_Homological_TopReadShiftIso
-- name    : WeilConjectures_Homological_TopReadShiftIso
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-03T07:54:47.430806+00:00
-- url     : https://prove2.me/theorems/075aff3c-74bf-5bda-97fd-01ef597e2b4f
-- title:
--   The shift identification $H^{e+2d}RF(N[-e])\cong H^{2d}RF(N[0])$
-- statement:
--   For an additive $F$ on an abelian category with enough injectives and $e,d\in\mathbb N$, `topReadShiftIso F e d` is the isomorphism $H^{e+2d}RF(N[-e])\cong H^{2d}RF(N[0])$, natural in $N$: the reading `rightDerivedSingleHomologyNatIso F e (2d)` with the degree $2d$ cast to $\mathbb Z$.
-- source:
--   J. Lipman, Notes on Derived Functors and Grothendieck Duality, Lecture Notes in Math. 1960, Springer, 2009, (1.5), pp. 21–22 ($\Delta$-functors, their composition and morphisms). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_35.hex_c8.Def_WeilConjectures_PoincareDuality_TraceFKDerivedSingleNat

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # The shift identification $H^{e+2d}RF(N[-e])\cong H^{2d}RF(N[0])$ -/

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits
open WeilConjectures.PoincareDuality.TraceFK (rightDerivedSingleHomologyNatIso)

namespace WeilConjectures.Homological

/-- The isomorphism `H^{e+2d} RF(N[-e]) ≅ H^{2d} RF(N[0])`, natural in `N`. -/
def topReadShiftIso {A C : Type*} [Category* A] [Category* C] [Abelian A] [Abelian C]
    [HasDerivedCategory A] [HasDerivedCategory C] [EnoughInjectives A] (F : A ⥤ C) [F.Additive]
    (e d : ℕ) :
    DerivedCategory.Plus.singleFunctor A (e : ℤ) ⋙ F.rightDerivedFunctorPlus ⋙
        DerivedCategory.Plus.homologyFunctor C ((e : ℤ) + 2 * (d : ℤ)) ≅
      DerivedCategory.Plus.singleFunctor A 0 ⋙ F.rightDerivedFunctorPlus ⋙
        DerivedCategory.Plus.homologyFunctor C (2 * (d : ℤ)) := by
  let m := rightDerivedSingleHomologyNatIso F e (2 * d)
  have he : (((2 * d : ℕ) : ℤ)) = 2 * (d : ℤ) := by push_cast; rfl
  rw [he] at m
  exact m

end WeilConjectures.Homological


