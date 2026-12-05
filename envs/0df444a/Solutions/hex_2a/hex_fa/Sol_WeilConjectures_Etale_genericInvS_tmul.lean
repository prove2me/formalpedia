-- Prove2me | solution 1 for WeilConjectures.Etale.genericInvS_tmul
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T03:39:34.88634+00:00
-- url     : https://prove2.me/submissions/842d80e3-4e48-4a49-a74c-bb0fff515a82

import Mathlib
import Definitions.hex_22.hex_d4.Def_WeilConjectures_Etale_BijectiveGenericFwdDefsHeavy1

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.genericInvS_tmul`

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
local notation "B'" => AdjoinRoot (X ^ e - C (w : B))
local notation "R₁" => B ⊗[A] O₁

/-- `genericInvS` on pure tensors -/
theorem _root_.solution (hπB : IsUnit (algebraMap R₁ (Localization.Away (algebraMap A R₁ π))
      ((algebraMap B R₁) πB))) (o : O₁) (b : B') :
    letI := (adjoinRootPowMap π e d).toAlgebra
    letI := (adjoinRootUniformizerMap π πB e w hw).toAlgebra
    genericInvS π πB e d w hw hπB (o ⊗ₜ b) =
      genericInvO₁ π e d o * genericInvB' π πB e d w hw hπB b := by
  rfl

end WeilConjectures.Etale

end
