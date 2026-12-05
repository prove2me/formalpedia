-- Prove2me | solution 1 for WeilConjectures.Homological.ShiftStep.singleRead_zero_heq
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T22:45:35.290228+00:00
-- url     : https://prove2.me/submissions/0f9662e3-8d53-4be7-ac95-e6f60913f946

import Mathlib
import Definitions.hex_8b.hex_ec.Def_WeilConjectures_Homological_ShiftStep_SingleStep

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Homological.ShiftStep.singleRead_zero_heq`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory

namespace WeilConjectures.Homological

variable {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]
  [HasDerivedCategory A] [HasDerivedCategory B] {Φ Ψ : DerivedCategory.Plus A ⥤ DerivedCategory.Plus B}

namespace ShiftStep

/-- The shifted reading in degree zero is the identity -/
theorem _root_.solution (σ : ShiftStep Φ) [IsIso σ] (q : ℕ) :
    HEq (σ.singleRead 0 q)
      (Iso.refl (DerivedCategory.Plus.singleFunctor A 0 ⋙ Φ ⋙
        DerivedCategory.Plus.homologyFunctor B (q : ℤ))) := by
  delta ShiftStep.singleRead
  rw [Nat.recAux_zero]
  exact cast_heq _ _

end ShiftStep

end WeilConjectures.Homological
end

end
