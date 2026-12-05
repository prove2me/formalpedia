-- Prove2me | solution 1 for WeilConjectures.Etale.bijective_restrict_preimage_of_isIso
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T22:44:22.914895+00:00
-- url     : https://prove2.me/submissions/816a7b35-b014-45cd-8311-61bb2571d9d6

import Mathlib
import Theorems.hex_e5.hex_e3.Thm_WeilConjectures_Etale_bijective_comp_commRingCat

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.bijective_restrict_preimage_of_isIso`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

open CategoryTheory AlgebraicGeometry IsLocalRing

namespace WeilConjectures.Etale

/-- Bijectivity of restriction is invariant under isomorphism -/
theorem _root_.solution {X Y : Scheme.{0}} (φ : X ⟶ Y) [IsIso φ]
    (W : Y.Opens) (h : Function.Bijective (Y.presheaf.map (homOfLE (le_top : W ≤ ⊤)).op)) :
    Function.Bijective (X.presheaf.map (homOfLE (le_top : φ ⁻¹ᵁ W ≤ ⊤)).op) := by
  have hn := φ.naturality (homOfLE (le_top : W ≤ ⊤)).op
  have e : X.presheaf.map (homOfLE (le_top : φ ⁻¹ᵁ W ≤ ⊤)).op =
      inv (φ.app ⊤) ≫ Y.presheaf.map (homOfLE (le_top : W ≤ ⊤)).op ≫ φ.app W := by
    rw [hn, IsIso.inv_hom_id_assoc]
    rfl
  rw [e]
  exact bijective_comp_commRingCat _ _ (ConcreteCategory.bijective_of_isIso (inv (φ.app ⊤)))
    (bijective_comp_commRingCat _ _ h (ConcreteCategory.bijective_of_isIso (φ.app W)))

end WeilConjectures.Etale
end

end
