-- Prove2me | solution 1 for WeilConjectures.Etale.pbAux2
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T22:22:24.520478+00:00
-- url     : https://prove2.me/submissions/453bc003-3bc8-4173-9fcf-6c846299b48c

import Mathlib

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.pbAux2`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite Abelian AlgebraicGeometry

namespace WeilConjectures.Etale

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

universe u

/-- Pullback identity for iterated fibre products (second projection) -/
theorem _root_.solution {X Y T : Scheme.{u}} (f : X ⟶ Y) (π : T ⟶ X) (l : T ⟶ pullback f (π ≫ f)) :
    l ≫ (pullbackLeftPullbackSndIso f f π).inv ≫ pullback.fst (pullback.snd f f) π ≫
      pullback.snd f f = l ≫ pullback.snd f (π ≫ f) ≫ π := by
  simp

end WeilConjectures.Etale
end

end
