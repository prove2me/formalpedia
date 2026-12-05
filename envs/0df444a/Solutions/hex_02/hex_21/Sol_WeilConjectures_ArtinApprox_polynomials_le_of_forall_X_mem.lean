-- Prove2me | solution 1 for WeilConjectures.ArtinApprox.polynomials_le_of_forall_X_mem
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-11-28T17:42:35.949378+00:00
-- url     : https://prove2.me/submissions/24872c26-6f9f-443f-829d-f8921c672541

import Mathlib

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.ArtinApprox.polynomials_le_of_forall_X_mem`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

namespace WeilConjectures.ArtinApprox

open IsLocalRing MvPolynomial

universe u v

section Core

variable (K : Type u) [Field K]

variable {K}

/-- A subalgebra of power series containing the variables contains the polynomials -/
theorem _root_.solution {n : ℕ} {R : Subalgebra K (MvPowerSeries (Fin n) K)}
    (hX : ∀ i, (MvPowerSeries.X i : MvPowerSeries (Fin n) K) ∈ R) :
    (MvPolynomial.coeToMvPowerSeries.algHom K).range ≤ R := by
  rintro _ ⟨p, rfl⟩
  induction p using MvPolynomial.induction_on with
  | C a =>
    rw [← MvPolynomial.algebraMap_eq, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AlgHom.commutes]
    exact R.algebraMap_mem a
  | add p q hp hq =>
    rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_add]
    exact R.add_mem hp hq
  | mul_X p i hp =>
    rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_mul]
    refine R.mul_mem hp ?_
    simpa [MvPolynomial.coeToMvPowerSeries.algHom_apply] using hX i

end Core

end WeilConjectures.ArtinApprox
end

end
