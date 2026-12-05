-- Prove2me | solution 1 for WeilConjectures.Etale.genericFwd_invO1
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T21:18:52.422466+00:00
-- url     : https://prove2.me/submissions/77ece5fe-ca15-4f26-b30a-82b7ff04c795

import Mathlib
import Theorems.hex_fb.hex_50.Thm_WeilConjectures_Etale_genericFwd_algebraMap
import Theorems.hex_7c.hex_c3.Thm_WeilConjectures_Etale_tensorToBaseChange_includeRight

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.genericFwd_invO1`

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

/-- `genericFwd` after `genericInvO₁` -/
theorem _root_.solution (o : O₁) :
    letI := (adjoinRootPowMap π e d).toAlgebra
    letI := (adjoinRootUniformizerMap π πB e w hw).toAlgebra
    genericFwd π πB e d w hw (genericInvO₁ π e d o) =
      algebraMap (O₁ ⊗[A₁] B') (Localization.Away (algebraMap A (O₁ ⊗[A₁] B') π))
        (o ⊗ₜ[A₁] (1 : B')) := by
  let _ := (adjoinRootPowMap π e d).toAlgebra
  let _ := (adjoinRootUniformizerMap π πB e w hw).toAlgebra
  exact (genericFwd_algebraMap π πB e d w hw _).trans
    (congrArg _ (tensorToBaseChange_includeRight π πB e d w hw o))

end WeilConjectures.Etale

end
