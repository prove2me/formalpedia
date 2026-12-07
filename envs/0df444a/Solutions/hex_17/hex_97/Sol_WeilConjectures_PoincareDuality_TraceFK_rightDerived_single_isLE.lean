-- Prove2me | solution 1 for WeilConjectures.PoincareDuality.TraceFK.rightDerived_single_isLE
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T07:38:48.308834+00:00
-- url     : https://prove2.me/submissions/16292ab8-74a9-4ad2-b4ea-afaa6194c16d

import Mathlib
import Definitions.hex_b1.hex_38.Def_WeilConjectures_PoincareDuality_TraceFKRightDerivedSingleAmplitude

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.PoincareDuality.TraceFK.rightDerived_single_isLE`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

open private WeilConjectures.PoincareDuality.TraceFK.rightDerivedSingleShift from Definitions.hex_b1.hex_38.Def_WeilConjectures_PoincareDuality_TraceFKRightDerivedSingleAmplitude

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian DerivedCategory

namespace WeilConjectures.PoincareDuality.TraceFK
open private rightDerivedSingleShift from Definitions.hex_b1.hex_38.Def_WeilConjectures_PoincareDuality_TraceFKRightDerivedSingleAmplitude

variable {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]
  [HasDerivedCategory A] [HasDerivedCategory B] [EnoughInjectives A]
  (F : A ⥤ B) [F.Additive]

set_option backward.isDefEq.respectTransparency.types false in

/-- Amplitude of derived functors on shifted objects -/
theorem _root_.solution (X : A) (d : ℤ)
    (h : (F.rightDerivedFunctorPlus.obj ((DerivedCategory.Plus.singleFunctor A 0).obj X)).IsLE d)
    (i : ℤ) :
    (F.rightDerivedFunctorPlus.obj ((DerivedCategory.Plus.singleFunctor A i).obj X)).IsLE (i + d) := by
  let D := F.rightDerivedFunctorPlus
  let S := DerivedCategory.Plus.singleFunctors A
  have haux : ∀ (i q : ℤ), i + d < q →
      IsZero ((DerivedCategory.Plus.homologyFunctor B q).obj (D.obj ((S.functor i).obj X))) := by
    intro i
    induction i using Int.induction_on with
    | zero =>
      intro q hq
      let : (D.obj ((S.functor 0).obj X)).IsLE d := h
      exact DerivedCategory.Plus.isZero_homology_of_isLE _ d q (by omega)
    | succ i ih =>
      intro q hq
      obtain ⟨r, rfl⟩ : ∃ r : ℤ, q = r + 1 := ⟨q - 1, by omega⟩
      exact (ih r (by omega)).of_iso (rightDerivedSingleShift F X i r).symm
    | pred i ih =>
      intro q hq
      let a : ℤ := -(i : ℤ) - 1
      have he : a + 1 = -(i : ℤ) := by omega
      have h' : IsZero ((DerivedCategory.Plus.homologyFunctor B (q + 1)).obj
          (D.obj ((S.functor (a + 1)).obj X))) := by
        rw [he]
        exact ih (q + 1) (by omega)
      exact h'.of_iso (rightDerivedSingleShift F X a q)
  apply ((D.obj ((S.functor i).obj X)).isLE_ι_obj_iff _).1
  exact (DerivedCategory.isLE_iff _ _).2 (haux i)

end WeilConjectures.PoincareDuality.TraceFK
end

end
