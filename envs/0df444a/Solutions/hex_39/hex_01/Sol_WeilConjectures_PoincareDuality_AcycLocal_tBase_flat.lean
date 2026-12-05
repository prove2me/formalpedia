-- Prove2me | solution 1 for WeilConjectures.PoincareDuality.AcycLocal.tBase_flat
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T07:27:05.849005+00:00
-- url     : https://prove2.me/submissions/fbb50f61-b3f3-4865-aaaf-15c1c9157c4f

import Mathlib
import Definitions.hex_1e.hex_d6.Def_WeilConjectures_PoincareDuality_AcycLocalOrigin
import Theorems.hex_53.hex_a6.Thm_RingHom_IsIndEtale_flat

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.PoincareDuality.AcycLocal.tBase_flat`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section
set_option autoImplicit false
set_option linter.style.haveILetI false

open Polynomial IsLocalRing CategoryTheory CategoryTheory.Limits
open scoped TensorProduct

namespace WeilConjectures.PoincareDuality.AcycLocal

open WeilConjectures.Etale.Henselization WeilConjectures.Etale

section THens

variable (A : Type) [CommRing A] (I : Ideal A)

/-- The henselization along (I, X) is flat over A -/
theorem _root_.solution : (tBase A I).Flat := by
  refine RingHom.Flat.comp ?_ (algebraicHenselization_isIndEtale _).flat
  rw [← Polynomial.algebraMap_eq]
  exact RingHom.flat_algebraMap_iff.mpr inferInstance

end THens

end WeilConjectures.PoincareDuality.AcycLocal
end

end
