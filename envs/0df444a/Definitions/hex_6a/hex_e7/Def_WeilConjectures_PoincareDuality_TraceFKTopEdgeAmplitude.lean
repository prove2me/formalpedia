-- Prove2me | Definitions.hex_6a.hex_e7.Def_WeilConjectures_PoincareDuality_TraceFKTopEdgeAmplitude
-- name    : WeilConjectures_PoincareDuality_TraceFKTopEdgeAmplitude
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T20:46:20.953185+00:00
-- url     : https://prove2.me/theorems/6ae7f148-5a7b-51ab-8a90-0f38d826e794
-- title:
--   t-structures on bounded-below derived categories
-- statement:
--   `tA`, `tB`: the canonical t-structures.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_ba.hex_15.Def_WeilConjectures_TraceFormula_AdditivityNaturalShift

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # t-structures on bounded-below derived categories -/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated CategoryTheory.Abelian DerivedCategory

namespace WeilConjectures.PoincareDuality.TraceFK



section

variable {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]
  [HasDerivedCategory A] [HasDerivedCategory B] [EnoughInjectives A]
  (F : A ⥤ B) [F.Additive] (P : A → Prop) (d : ℤ)

/-- The canonical t-structure on the bounded-below derived category of `A`. -/
private abbrev tA := DerivedCategory.Plus.TStructure.t (C := A)
/-- The canonical t-structure on the bounded-below derived category of `B`. -/
private abbrev tB := DerivedCategory.Plus.TStructure.t (C := B)

set_option backward.isDefEq.respectTransparency.types false in
private theorem upper_of_single
    (hP : ∀ {X Y : A}, (X ≅ Y) → P X → P Y)
    (hsingle : ∀ (i : ℤ) (X : A), P X →
      (F.rightDerivedFunctorPlus.obj ((DerivedCategory.Plus.singleFunctor A i).obj X)).IsLE (i + d))
    (K : DerivedCategory.Plus A) (a : ℤ) [K.IsGE a] [K.IsLE a]
    (hK : P ((DerivedCategory.Plus.homologyFunctor A a).obj K)) :
    (F.rightDerivedFunctorPlus.obj K).IsLE (a + d) := by
  obtain ⟨X, ⟨e⟩⟩ := DerivedCategory.exists_iso_singleFunctor_obj_of_isGE_of_isLE (DerivedCategory.Plus.ι.obj K) a
  have hX : P X := hP ((DerivedCategory.homologyFunctor A a).mapIso e ≪≫
    (DerivedCategory.singleFunctorCompHomologyFunctorIso A a).app X) hK
  have := hsingle a X hX
  let e' : K ≅ (DerivedCategory.Plus.singleFunctor A a).obj X :=
    DerivedCategory.Plus.ι.preimageIso
      (e ≪≫ ((DerivedCategory.Plus.singleFunctorιIso A a).app X).symm)
  exact (tB (B := B)).isLE_of_iso (F.rightDerivedFunctorPlus.mapIso e'.symm) _

end

end WeilConjectures.PoincareDuality.TraceFK


