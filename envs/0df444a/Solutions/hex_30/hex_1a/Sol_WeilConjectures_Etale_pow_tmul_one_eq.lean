-- Prove2me | solution 1 for WeilConjectures.Etale.pow_tmul_one_eq
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T03:33:03.025582+00:00
-- url     : https://prove2.me/submissions/187fe412-d9fb-4d16-9b2c-b71bb9b979f9

import Mathlib
import Definitions.hex_05.hex_27.Def_WeilConjectures_Etale_FormallyUnramifiedAdjoinRootPowTensorDefs

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.pow_tmul_one_eq`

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

/-- $y^d\otimes1=1\otimes\pi_Bt$ in $S$ -/
theorem _root_.solution :
    letI := (adjoinRootPowMap π e d).toAlgebra
    letI := (adjoinRootUniformizerMap π πB e w hw).toAlgebra
    (AdjoinRoot.root (X ^ (e * d) - C π) ^ d) ⊗ₜ[A₁] (1 : B') =
      (1 : O₁) ⊗ₜ[A₁] (AdjoinRoot.of (X ^ e - C (w : B)) πB * AdjoinRoot.root _) := by
  let _ := (adjoinRootPowMap π e d).toAlgebra
  let _ := (adjoinRootUniformizerMap π πB e w hw).toAlgebra
  have h1 : AdjoinRoot.root (X ^ (e * d) - C π) ^ d =
      algebraMap A₁ O₁ (AdjoinRoot.root (X ^ e - C π)) := by
    show _ = adjoinRootPowMap π e d _
    simp [adjoinRootPowMap]
  have h2 : AdjoinRoot.of (X ^ e - C (w : B)) πB * AdjoinRoot.root _ =
      algebraMap A₁ B' (AdjoinRoot.root (X ^ e - C π)) := by
    show _ = adjoinRootUniformizerMap π πB e w hw _
    simp [adjoinRootUniformizerMap]
  rw [h1, h2, ← Algebra.TensorProduct.algebraMap_apply, Algebra.TensorProduct.algebraMap_apply']

end WeilConjectures.Etale

end
