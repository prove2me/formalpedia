-- Prove2me | solution 1 for WeilConjectures.GaloisCohomology.isZero_of_sylow
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-11-30T14:51:49.493896+00:00
-- url     : https://prove2.me/submissions/15528e78-4685-4b5e-9853-ca390bc08e57

import Mathlib
import Definitions.hex_3a.hex_ae.Def_WeilConjectures_GaloisCohomology_Transfer

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.GaloisCohomology.isZero_of_sylow`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

universe u

open CategoryTheory Limits

namespace WeilConjectures.GaloisCohomology

variable {k G : Type u} [CommRing k] [Group G]

/-- Group cohomology of a finite group vanishes if it vanishes on all Sylow subgroups -/
theorem _root_.solution [Finite G] (A : Rep.{u} k G) (n : ℕ)
    (h : ∀ (p : ℕ) [Fact p.Prime] (P : Sylow p G),
      IsZero (groupCohomology (Rep.res P.1.subtype A) n)) :
    IsZero (groupCohomology A n) := by
  rw [ModuleCat.isZero_iff_subsingleton]
  refine ⟨fun x y ↦ ?_⟩
  suffices ∀ x : groupCohomology A n, x = 0 by rw [this x, this y]
  intro x
  have hdvd : ∀ (p : ℕ) [Fact p.Prime] (P : Sylow p G), addOrderOf x ∣ P.1.index :=
    fun p _ P ↦ addOrderOf_dvd_of_nsmul_eq_zero (index_nsmul_eq_zero P.1 A n (h p P) x)
  by_contra hx
  have h1 : addOrderOf x ≠ 1 := by rwa [Ne, AddMonoid.addOrderOf_eq_one_iff]
  obtain ⟨q, hq, hqx⟩ := Nat.exists_prime_and_dvd h1
  have : Fact q.Prime := ⟨hq⟩
  obtain ⟨P⟩ : Nonempty (Sylow q G) := inferInstance
  exact P.not_dvd_index (hqx.trans (hdvd q P))

end WeilConjectures.GaloisCohomology
end

end
