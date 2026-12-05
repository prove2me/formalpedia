-- Prove2me | solution 1 for WeilConjectures.Etale.localHenselization_local_and_maximalIdeal
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T07:29:18.993095+00:00
-- url     : https://prove2.me/submissions/f7af52ba-5345-4351-815b-55df553f71d6

import Mathlib
import Theorems.hex_5c.hex_3b.Thm_WeilConjectures_Etale_localHenselization_maximalIdeal

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.localHenselization_local_and_maximalIdeal`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

universe u

open IsLocalRing
open WeilConjectures.Etale.Henselization

namespace WeilConjectures.Etale

/-- The henselization is local with maximal ideal $\mathfrak m R^h$ -/
theorem _root_.solution
    (R : Type u) [hRingR : CommRing R] [hLocalR : IsLocalRing R] :
    IsLocalRing (pairHenselization (maximalIdeal R)) ∧
      maximalIdeal (pairHenselization (maximalIdeal R)) =
        (maximalIdeal R).map (algebraMap R (pairHenselization (maximalIdeal R))) := by
  exact ⟨inferInstance, localHenselization_maximalIdeal R⟩

end WeilConjectures.Etale
end

end
