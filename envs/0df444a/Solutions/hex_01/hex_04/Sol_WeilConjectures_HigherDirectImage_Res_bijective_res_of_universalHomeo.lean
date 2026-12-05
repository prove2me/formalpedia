-- Prove2me | solution 1 for WeilConjectures.HigherDirectImage.Res.bijective_res_of_universalHomeo
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T18:53:31.274543+00:00
-- url     : https://prove2.me/submissions/2ac0389d-e1c4-4643-abf8-ae980b371494

import Mathlib
import Definitions.hex_ef.hex_21.Def_WeilConjectures_HigherDirectImage_CurveRadIntHeavy

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.HigherDirectImage.Res.bijective_res_of_universalHomeo`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite Abelian AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.HigherDirectImage.Res

open WeilConjectures.Etale WeilConjectures.Etale.GabberAffine

universe u

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

variable {X Y : Scheme.{u}} (g : Y ⟶ X)

variable [IsIntegralHom g] [UniversallyInjective g] [Surjective g]

/-- Étale cohomology is invariant under universal homeomorphisms (all sheaves) -/
theorem _root_.solution (F : SmallEtaleAbelianSheaf X) (q : ℕ) :
    Function.Bijective (GabberAffine.res g F q) :=
  bijective_res_of_isIso_unit_integral g F q

end WeilConjectures.HigherDirectImage.Res
end

end
