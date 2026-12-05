-- Prove2me | solution 1 for AlgebraicGeometry.Etale.identity_of_pullback_thickening
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T22:57:54.723373+00:00
-- url     : https://prove2.me/submissions/43afab0a-dc9c-4126-a016-32d9dea7647c

import Mathlib
import Definitions.hex_d4.hex_91.Def_AlgebraicGeometry_Etale_FullyFaithfulPullbackThickeningHeavy

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `AlgebraicGeometry.Etale.identity_of_pullback_thickening`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false
noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open FiniteFields.Etale

/-- An endomorphism which is the identity over a thickening is the identity -/
theorem _root_.solution
    {S0 S : Scheme.{u}} (i : S0 ⟶ S) [IsClosedImmersion i] [Surjective i]
    {X : S.Etale} (a : X ⟶ X)
    (ha : (smallEtaleBaseChange i).map a = 𝟙 ((smallEtaleBaseChange i).obj X)) :
    a = 𝟙 X := by
  apply (AlgebraicGeometry.Etale.fullyFaithful_pullback_thickening i).map_injective
  simpa only [CategoryTheory.Functor.map_id] using ha
end

end
