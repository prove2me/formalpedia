-- Prove2me | solution 1 for AlgebraicGeometry.etaleScheme_thickening_equivalence_functor
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T07:29:04.846656+00:00
-- url     : https://prove2.me/submissions/e6342434-ddd7-43fa-9635-f91bce15d2ec

import Mathlib
import Definitions.hex_ad.hex_80.Def_AlgebraicGeometry_EtaleSchemeThickeningEquivalenceHeavy

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `AlgebraicGeometry.etaleScheme_thickening_equivalence_functor`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false
noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open FiniteFields.Etale

open AlgebraicGeometry in

/-- The equivalence of étale sites along a thickening is base change -/
theorem _root_.solution
    {S0 S : Scheme.{u}} (i : S0 ⟶ S) [IsClosedImmersion i] [Surjective i] :
    (AlgebraicGeometry.etaleScheme_thickening_equivalence i).functor =
      smallEtaleBaseChange i := by
  rfl
end

end
