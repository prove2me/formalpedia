-- Prove2me | Definitions.hex_71.hex_79.Def_WeilConjectures_Etale_Henselization_HenselianLocalHenselizationEquivHeavy
-- name    : WeilConjectures_Etale_Henselization_HenselianLocalHenselizationEquivHeavy
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T07:53:22.739051+00:00
-- url     : https://prove2.me/theorems/71792100-ece7-5a99-bcf5-e6bcda97be06
-- title:
--   A henselian local ring is its own henselization
-- statement:
--   For a henselian local ring $R$, `henselianLocalHenselizationEquiv R` is an $R$-algebra isomorphism from the henselization of the pair $(R,\mathfrak m_R)$ to $R$.
-- source:
--   Stacks Project, chapter More on Algebra (chapter PDF compiled 2026-07-14), Lemma 12.1 (tag 0A02), p. 34. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_95.hex_ca.Def_WeilConjectures_ArtinApprox_ReductionHenselHeavy2

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # A henselian local ring is its own henselization -/

set_option autoImplicit false

noncomputable section

universe u

namespace WeilConjectures.Etale.Henselization

/-- The `R`-algebra isomorphism from the henselization of `(R, 𝔪)` to a henselian local ring `R`. -/
noncomputable def henselianLocalHenselizationEquiv
    (R : Type u) [CommRing R] [HenselianLocalRing R] :
    WeilConjectures.Etale.Henselization.pairHenselization
      (IsLocalRing.maximalIdeal R) ≃ₐ[R] R := by
  classical
  have hIR : (IsLocalRing.maximalIdeal R).map (algebraMap R R) ≤ IsLocalRing.maximalIdeal R := by
    rw [Algebra.algebraMap_self, Ideal.map_id]
  let lift := WeilConjectures.ArtinApprox.pairHenselizationLift hIR
  have hlg : ((lift : _ →ₐ[R] R) : _ →+* R).comp
      (algebraMap R (WeilConjectures.Etale.Henselization.pairHenselization
        (IsLocalRing.maximalIdeal R))) = RingHom.id R := by
    ext r
    exact lift.commutes r
  let e := WeilConjectures.ArtinApprox.pairHenselizationEquivOfRetraction hIR
    (algebraMap R _) (by rw [Algebra.algebraMap_self, RingHom.comp_id]) hlg
  exact AlgEquiv.ofRingEquiv (f := e) (fun r ↦ lift.commutes r)

end WeilConjectures.Etale.Henselization


