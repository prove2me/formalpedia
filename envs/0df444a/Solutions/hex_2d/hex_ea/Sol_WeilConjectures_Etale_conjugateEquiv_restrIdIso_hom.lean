-- Prove2me | solution 1 for WeilConjectures.Etale.conjugateEquiv_restrIdIso_hom
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T19:15:59.380675+00:00
-- url     : https://prove2.me/submissions/be7cc5bc-24e5-4136-ac3f-1c62bd10d1e4

import Mathlib
import Definitions.hex_6b.hex_b1.Def_WeilConjectures_Etale_SplitCovers

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.conjugateEquiv_restrIdIso_hom`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

open CategoryTheory AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale

namespace WeilConjectures.Etale

/-- The identification $1^*\cong\mathrm{id}$ is conjugate to $1_*\cong\mathrm{id}$ -/
theorem _root_.solution (X : Scheme.{0}) :
    conjugateEquiv Adjunction.id (restrAdj (𝟙 X)) (restrIdIso X).hom =
      (smallEtalePushforwardId X).inv := by
  rw [restrIdIso, Iso.trans_hom, ← conjugateEquiv_comp Adjunction.id
    (smallEtalePullbackPushforwardAdjunction (𝟙 X)) (restrAdj (𝟙 X))]
  have h1 : conjugateEquiv (smallEtalePullbackPushforwardAdjunction (𝟙 X)) (restrAdj (𝟙 X))
      (restrIsoPullback (𝟙 X)).hom = 𝟙 _ := by
    simp [restrIsoPullback, Adjunction.leftAdjointUniq]
  rw [h1, Category.comp_id]
  exact Adjunction.conjugateEquiv_leftAdjointIdIso_hom _ _

end WeilConjectures.Etale
end

end
