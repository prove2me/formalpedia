-- Prove2me | solution 1 for WeilConjectures.Etale.tensorToBaseChange_tmul
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T21:00:48.644802+00:00
-- url     : https://prove2.me/submissions/370a5271-0420-4e87-83fc-c629ddc541a2

import Mathlib
import Definitions.hex_48.hex_d9.Def_WeilConjectures_Etale_TensorToBaseChange

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.tensorToBaseChange_tmul`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

open Polynomial TensorProduct

namespace WeilConjectures.Etale

variable {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]
  (π : A) (πB : B) (e d : ℕ) (w : Bˣ) (hw : algebraMap A B π = w * πB ^ e)

local notation "A₁" => AdjoinRoot (X ^ e - C π)
local notation "O₁" => AdjoinRoot (X ^ (e * d) - C π)
local notation "B'" => AdjoinRoot (X ^ e - C (w : B))

/-- `tensorToBaseChange` on pure tensors -/
theorem _root_.solution (b : B) (o : O₁) :
    letI := (adjoinRootPowMap π e d).toAlgebra
    letI := (adjoinRootUniformizerMap π πB e w hw).toAlgebra
    tensorToBaseChange π πB e d w hw (b ⊗ₜ o) = o ⊗ₜ[A₁] (AdjoinRoot.of (X ^ e - C (w : B)) b) := by
  let _ := (adjoinRootPowMap π e d).toAlgebra
  let _ := (adjoinRootUniformizerMap π πB e w hw).toAlgebra
  show (Algebra.TensorProduct.includeRight (R := A₁) (A := O₁) (B := B')
      (algebraMap B B' b)) * (o ⊗ₜ[A₁] (1 : B')) = _
  rw [Algebra.TensorProduct.includeRight_apply, Algebra.TensorProduct.tmul_mul_tmul, one_mul,
    mul_one, AdjoinRoot.algebraMap_eq]

end WeilConjectures.Etale

end
