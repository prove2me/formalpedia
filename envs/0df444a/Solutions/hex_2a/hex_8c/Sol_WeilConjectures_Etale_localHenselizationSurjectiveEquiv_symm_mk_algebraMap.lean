-- Prove2me | solution 1 for WeilConjectures.Etale.localHenselizationSurjectiveEquiv_symm_mk_algebraMap
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T09:12:06.60102+00:00
-- url     : https://prove2.me/submissions/2d0edf5b-529b-4d6b-9467-53ca7c729b25

import Mathlib
import Definitions.hex_4b.hex_3c.Def_WeilConjectures_ArtinApprox_ReductionHensel
import Definitions.hex_ce.hex_1b.Def_WeilConjectures_ArtinApprox_ReductionHenselHeavy1
import Definitions.hex_95.hex_ca.Def_WeilConjectures_ArtinApprox_ReductionHenselHeavy2
import Definitions.hex_e7.hex_61.Def_WeilConjectures_Etale_LocalHenselizationSurjectiveEquivHeavy
import Theorems.hex_50.hex_4e.Thm_WeilConjectures_ArtinApprox_maximalIdeal_pairHenselization
import Theorems.hex_1c.hex_cf.Thm_WeilConjectures_ArtinApprox_pairHenselization_algHom_ext

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.localHenselizationSurjectiveEquiv_symm_mk_algebraMap`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits IsLocalRing
open WeilConjectures.Etale.Henselization

namespace WeilConjectures.Etale

/-- The henselization of a quotient on elements -/
theorem _root_.solution
    {L B : Type u} [CommRing L] [IsLocalRing L] [CommRing B] [IsLocalRing B]
    (π : L →+* B) (hπ : Function.Surjective π) (l : L) :
    (localHenselizationSurjectiveEquiv π hπ).symm
      (Ideal.Quotient.mk ((RingHom.ker π).map
        (algebraMap L (pairHenselization (maximalIdeal L))))
          (algebraMap L (pairHenselization (maximalIdeal L)) l)) =
      algebraMap B (pairHenselization (maximalIdeal B)) (π l) := by
  unfold localHenselizationSurjectiveEquiv
  change WeilConjectures.ArtinApprox.quotLiftLB hπ
      (Ideal.Quotient.mk _ (algebraMap L (pairHenselization (maximalIdeal L)) l)) = _
  exact WeilConjectures.ArtinApprox.liftLB_algebraMap hπ l

end WeilConjectures.Etale
end

end
