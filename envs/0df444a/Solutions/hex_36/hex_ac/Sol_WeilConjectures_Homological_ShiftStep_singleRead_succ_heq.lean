-- Prove2me | solution 1 for WeilConjectures.Homological.ShiftStep.singleRead_succ_heq
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T22:45:34.10117+00:00
-- url     : https://prove2.me/submissions/d887e434-1639-4ad0-8878-73fa481a6e87

import Mathlib
import Definitions.hex_8b.hex_ec.Def_WeilConjectures_Homological_ShiftStep_SingleStep

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Homological.ShiftStep.singleRead_succ_heq`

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

/-- Recursive description of the shifted reading -/
theorem _root_.solution (σ : ShiftStep Φ) [IsIso σ] (i q : ℕ) :
    HEq (σ.singleRead (i + 1) q)
      ((σ.singleStep (i : ℤ) ((i : ℤ) + (q : ℤ))).symm ≪≫ σ.singleRead i q) := by
  delta ShiftStep.singleRead
  rw [Nat.recAux_succ]
  exact cast_heq _ _

end ShiftStep

end WeilConjectures.Homological
end

end
