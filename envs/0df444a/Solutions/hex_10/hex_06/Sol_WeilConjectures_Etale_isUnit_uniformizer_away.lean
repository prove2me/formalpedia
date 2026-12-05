-- Prove2me | solution 1 for WeilConjectures.Etale.isUnit_uniformizer_away
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T03:33:02.030598+00:00
-- url     : https://prove2.me/submissions/812f98f8-8a7d-4fc4-a5ee-b8b8e1120be6

import Mathlib

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.isUnit_uniformizer_away`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

open Polynomial TensorProduct

namespace WeilConjectures.Etale

variable {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]
  (π : A) (πB : B) (e d : ℕ) (w : Bˣ) (hw : algebraMap A B π = w * πB ^ e)

local notation "O₁" => AdjoinRoot (X ^ (e * d) - C π)
local notation "R₁" => B ⊗[A] O₁

include hw in
/-- $\pi_B$ is invertible in $R_1[1/\pi]$ -/
theorem _root_.solution (he : e ≠ 0) :
    IsUnit (algebraMap R₁ (Localization.Away (algebraMap A R₁ π)) ((algebraMap B R₁) πB)) := by
  have h := IsLocalization.Away.algebraMap_isUnit (S := Localization.Away (algebraMap A R₁ π))
    (algebraMap A R₁ π)
  have heq : algebraMap A R₁ π = algebraMap B R₁ (w : B) * (algebraMap B R₁ πB) ^ e := by
    rw [IsScalarTower.algebraMap_apply A B R₁, hw, map_mul, map_pow]
  rw [show algebraMap R₁ (Localization.Away (algebraMap A R₁ π)) (algebraMap A R₁ π) =
      algebraMap R₁ (Localization.Away (algebraMap A R₁ π))
        (algebraMap B R₁ (w : B) * (algebraMap B R₁ πB) ^ e) from congrArg _ heq,
    map_mul, map_pow] at h
  exact (isUnit_pow_iff he).1 (isUnit_of_mul_isUnit_right h)

end WeilConjectures.Etale

end
