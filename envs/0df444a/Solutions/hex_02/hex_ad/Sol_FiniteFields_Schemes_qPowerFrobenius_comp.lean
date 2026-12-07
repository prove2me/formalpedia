-- Prove2me | solution 1 for FiniteFields.Schemes.qPowerFrobenius_comp
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-05T12:57:59.071064+00:00
-- url     : https://prove2.me/submissions/6c2205b8-725c-4510-9513-44419084a8c4

import Mathlib
import Definitions.hex_85.hex_23.Def_FiniteFields_Schemes_GeneralFrobenius

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `FiniteFields.Schemes.qPowerFrobenius_comp`

Self-contained proof: it imports only Mathlib and the `Definitions` files.
-/

set_option autoImplicit false

noncomputable section

open CategoryTheory AlgebraicGeometry
open CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj
open FiniteFields.Schemes

universe u

variable {k : Type u} [Field k] [Finite k]
variable (p : ℕ) [Fact p.Prime] [CharP k p]

namespace FiniteFields.Schemes

open private qPowerFrobenius_app from Definitions.hex_85.hex_23.Def_FiniteFields_Schemes_GeneralFrobenius

/-- Iterated q-power Frobenius composes by addition of exponents. -/
theorem _root_.solution (X : Over (Spec (.of k))) (m n : ℕ) :
    qPowerFrobenius_over p X m ≫ qPowerFrobenius_over p X n =
      qPowerFrobenius_over p X (m + n) := by
  ext1
  rw [Over.comp_left]
  change qPowerFrobenius p X m ≫ qPowerFrobenius p X n =
    qPowerFrobenius p X (m + n)
  apply Scheme.Hom.ext'
  apply LocallyRingedSpace.Hom.ext'
  apply PresheafedSpace.hext
  · rfl
  · apply heq_of_eq
    apply NatTrans.ext
    ext U
    rename_i a
    erw [qPowerFrobenius_app]
    erw [qPowerFrobenius_app]
    erw [qPowerFrobenius_app]
    rw [← pow_mul, ← pow_add, Nat.add_comm m n]

end FiniteFields.Schemes

end
