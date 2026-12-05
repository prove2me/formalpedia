-- Prove2me | solution 1 for WeilConjectures.Etale.diesLocally_A1_one_of_H1
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T22:46:43.762093+00:00
-- url     : https://prove2.me/submissions/1f23c419-4870-4ce6-9ad0-48fcb840b63a

import Mathlib
import Theorems.hex_bf.hex_b2.Thm_WeilConjectures_Etale_diesLocally_of_subsingleton_milnor
import Theorems.hex_3b.hex_7e.Thm_WeilConjectures_Etale_normalHHyp_lam_one
import Theorems.hex_87.hex_01.Thm_WeilConjectures_Etale_subsingleton_milnor_of_normal

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.diesLocally_A1_one_of_H1`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

open CategoryTheory AlgebraicGeometry IsLocalRing FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.PoincareDuality.AcycLocal

namespace WeilConjectures.Etale

/-- Local vanishing of $H^1$ for the affine line over a strictly henselian ring -/
theorem _root_.solution (ℓ : ℕ) [Fact ℓ.Prime] (ν : ℕ) {A : Type} [CommRing A]
    [HenselianLocalRing A] [IsSepClosed (ResidueField A)] [IsNoetherianRing A]
    (hA : HasFiniteTypeModel A) (hℓ : IsUnit (ℓ : A))
    {K : Type} [Field K] [IsSepClosed K] (t : Spec (.of K) ⟶ Spec (.of A))
    {Ω : Type} [Field Ω] [IsSepClosed Ω] (a : Spec (.of Ω) ⟶ Spec (.of (Polynomial A)))
    (ha₁ : IsClosed ({a default} : Set (Spec (.of (Polynomial A)))))
    (ha₂ : (a ≫ piA1 A) default = IsLocalRing.closedPoint A)
    (hK : IsAlgOver (baseK t).hom) :
    DiesLocally t (piA1 A) a (Lam.{0} ℓ ν) 1 := by
  exact diesLocally_of_subsingleton_milnor t (piA1 A) a (Lam.{0} ℓ ν) 1
    (subsingleton_milnor_of_normal ℓ ν hA hℓ t a ha₁ ha₂ hK (Lam.{0} ℓ ν) 1
      (normalHHyp_lam_one ℓ ν))

end WeilConjectures.Etale
end

end
