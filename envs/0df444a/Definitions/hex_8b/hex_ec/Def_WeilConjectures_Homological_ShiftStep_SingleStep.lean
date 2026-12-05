-- Prove2me | Definitions.hex_8b.hex_ec.Def_WeilConjectures_Homological_ShiftStep_SingleStep
-- name    : WeilConjectures_Homological_ShiftStep_SingleStep
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-01T21:02:55.342955+00:00
-- url     : https://prove2.me/theorems/8bec7405-ab55-5f5b-9ac4-e524454ef6e3
-- title:
--   Reading $H^{i+q}\Phi(N[-i])$ as $H^q\Phi(N[0])$ through an invertible shift step
-- statement:
--   For a functor $\Phi:D^+(\mathcal A)\to D^+(\mathcal B)$ with an invertible shift step $\sigma$: `singleStep σ i q` is the isomorphism $H^q\Phi(N[-i])\cong H^{q+1}\Phi(N[-(i+1)])$, natural in $N$ (through $N[-i]\cong N[-(i+1)][1]$ and $\sigma$); `singleRead σ i q` is the iterated isomorphism $H^{i+q}\Phi(N[-i])\cong H^q\Phi(N[0])$, by induction on $i$.
-- source:
--   J. Lipman, Notes on Derived Functors and Grothendieck Duality, Lecture Notes in Math. 1960, Springer, 2009, (1.5), pp. 21–22 ($\Delta$-functors, their composition and morphisms). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_91.hex_33.Def_WeilConjectures_Homological_ShiftStep_ShiftStep

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Reading $H^{i+q}\Phi(N[-i])$ as $H^q\Phi(N[0])$ through an invertible shift step -/

set_option autoImplicit false

noncomputable section

open CategoryTheory

namespace WeilConjectures.Homological

variable {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]
  [HasDerivedCategory A] [HasDerivedCategory B] {Φ : DerivedCategory.Plus A ⥤ DerivedCategory.Plus B}

set_option backward.isDefEq.respectTransparency.types false in

/-- The isomorphism `H^q Φ(N[-i]) ≅ H^{q+1} Φ(N[-(i+1)])` given by an invertible shift step. -/
def ShiftStep.singleStep (σ : ShiftStep Φ) [IsIso σ] (i q : ℤ) :
    DerivedCategory.Plus.singleFunctor A i ⋙ Φ ⋙ DerivedCategory.Plus.homologyFunctor B q ≅
    DerivedCategory.Plus.singleFunctor A (i + 1) ⋙ Φ ⋙
      DerivedCategory.Plus.homologyFunctor B (q + 1) := by
  let S := DerivedCategory.Plus.singleFunctor A (i + 1)
  let H := DerivedCategory.Plus.homologyFunctor B q
  let sh := shiftFunctor (DerivedCategory.Plus A) (1 : ℤ)
  exact Functor.isoWhiskerRight
      ((DerivedCategory.Plus.singleFunctors A).shiftIso 1 i (i + 1) (by omega)).symm
      (Φ ⋙ H) ≪≫
    Functor.associator S sh (Φ ⋙ H) ≪≫
    Functor.isoWhiskerLeft S ((Functor.associator sh Φ H).symm ≪≫
      Functor.isoWhiskerRight (asIso σ) H ≪≫
      Functor.associator Φ (shiftFunctor (DerivedCategory.Plus B) (1 : ℤ)) H ≪≫
      Functor.isoWhiskerLeft Φ
        ((DerivedCategory.Plus.homologyFunctor B 0).shiftIso (1 : ℤ) q (q + 1) (by omega)))

set_option backward.isDefEq.respectTransparency.types false in

/-- The iterated isomorphism `H^{i+q} Φ(N[-i]) ≅ H^q Φ(N[0])`, by induction on `i`. -/
def ShiftStep.singleRead (σ : ShiftStep Φ) [IsIso σ] (i q : ℕ) :
    DerivedCategory.Plus.singleFunctor A (i : ℤ) ⋙ Φ ⋙
      DerivedCategory.Plus.homologyFunctor B ((i : ℤ) + (q : ℤ)) ≅
    DerivedCategory.Plus.singleFunctor A 0 ⋙ Φ ⋙ DerivedCategory.Plus.homologyFunctor B (q : ℤ) := by
  induction i with
  | zero => simp only [Nat.cast_zero, zero_add]; exact Iso.refl _
  | succ i ih =>
    simpa only [Nat.cast_succ, add_right_comm] using
      (σ.singleStep (i : ℤ) ((i : ℤ) + (q : ℤ))).symm ≪≫ ih

end WeilConjectures.Homological


