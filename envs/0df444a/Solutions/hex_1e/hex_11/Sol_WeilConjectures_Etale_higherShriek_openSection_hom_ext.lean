-- Prove2me | solution 1 for WeilConjectures.Etale.higherShriek_openSection_hom_ext
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T00:33:10.035226+00:00
-- url     : https://prove2.me/submissions/62329044-2356-492c-9fc0-07af0c5e6f82

import Mathlib
import Definitions.hex_10.hex_73.Def_WeilConjectures_Etale_RfShriek
import Theorems.hex_ff.hex_05.Thm_WeilConjectures_Etale_shriek_hom_ext_of_pullback

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.higherShriek_openSection_hom_ext`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

open CategoryTheory AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale

namespace WeilConjectures.Etale

/-- Maps out of the degree-zero compactly supported image along an open section are determined by restriction -/
theorem _root_.solution {U X : Scheme.{0}} (σ : U ⟶ X) [IsOpenImmersion σ]
    {M : SmallEtaleAbelianSheaf U} {F N : SmallEtaleAbelianSheaf X}
    (e : F ≅ (RfShriek.higher σ (𝟙 X) 0).obj M) (f g : F ⟶ N)
    (h : (smallEtalePullback σ).map f = (smallEtalePullback σ).map g) : f = g := by
  let e₁ : F ≅ (shriek σ).obj M :=
    e ≪≫ (higherDirectImageZeroIso (𝟙 X)).app _ ≪≫ (smallEtalePushforwardId X).app _
  have k : e₁.inv ≫ f = e₁.inv ≫ g := by
    apply shriek_hom_ext_of_pullback σ
    rw [Functor.map_comp, Functor.map_comp, h]
  exact (cancel_epi e₁.inv).1 k

end WeilConjectures.Etale
end

end
