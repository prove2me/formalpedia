-- Prove2me | solution 1 for WeilConjectures.GaloisCohomology.isZero_inflation_iff
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-11-30T19:32:07.51816+00:00
-- url     : https://prove2.me/submissions/2a614d46-a288-41db-82f7-6dc0c859ff37

import Mathlib
import Definitions.hex_09.hex_2c.Def_WeilConjectures_GaloisCohomology_Inflation
import Definitions.hex_3a.hex_ae.Def_WeilConjectures_GaloisCohomology_Transfer
import Definitions.hex_15.hex_85.Def_WeilConjectures_GaloisCohomology_InflationHeavy
import Theorems.hex_04.hex_16.Thm_WeilConjectures_GaloisCohomology_isZero_of_coinduced

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.GaloisCohomology.isZero_inflation_iff`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

universe u

open CategoryTheory Limits

namespace WeilConjectures.GaloisCohomology

variable {k G : Type u} [CommRing k] [Group G]

section Inflation

variable (H : Subgroup G) [H.Normal]

/-- Vanishing of cohomology of the quotient by an acyclic normal subgroup -/
theorem _root_.solution : ∀ (n : ℕ) (A : Rep.{u} k G),
    (∀ i, IsZero (groupCohomology (Rep.res H.subtype A) (i + 1))) →
    (IsZero (groupCohomology (A.quotientToInvariants H) (n + 1)) ↔
      IsZero (groupCohomology A (n + 1)))
  | 0, A, hA => isZero_H1_inflation_iff H A (hA 0)
  | n + 1, A, hA => by
    have hS := shiftSeq_shortExact A
    have hres := (Rep.shortExact_res H.subtype).2 hS
    have hB : ∀ i, IsZero (groupCohomology (Rep.res H.subtype (cokernel (unitHom ⊥ A))) (i + 1)) :=
      fun i ↦ by
        have hi := groupCohomology.isIso_δ_of_isZero hres (i + 1) (isZero_res_freeMod A H i)
          (isZero_res_freeMod A H (i + 1))
        exact (hA (i + 1)).of_iso (@asIso _ _ _ _ _ hi)
    have hG := groupCohomology.isIso_δ_of_isZero hS (n + 1) (isZero_freeMod A n)
      (isZero_freeMod A (n + 1))
    have hI := shortExact_invariants H hS (hA 0)
    have hQ := groupCohomology.isIso_δ_of_isZero hI (n + 1)
      (isZero_quotientToInvariants_freeMod A H n) (isZero_quotientToInvariants_freeMod A H (n + 1))
    have ih := solution n (cokernel (unitHom ⊥ A)) hB
    let eG := @asIso _ _ _ _ _ hG
    let eQ := @asIso _ _ _ _ _ hQ
    constructor
    · intro h
      exact (ih.1 (h.of_iso eQ)).of_iso eG.symm
    · intro h
      exact (ih.2 (h.of_iso eG)).of_iso eQ.symm

end Inflation

end WeilConjectures.GaloisCohomology
end

end
