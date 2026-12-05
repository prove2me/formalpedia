-- Prove2me | solution 1 for WeilConjectures.ArtinApprox.sub_mem_of_forall_X
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-11-28T17:42:37.029046+00:00
-- url     : https://prove2.me/submissions/9971091e-5107-4b7a-a460-2248380bc9a1

import Mathlib

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.ArtinApprox.sub_mem_of_forall_X`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

namespace WeilConjectures.ArtinApprox

open IsLocalRing MvPolynomial

universe u v

section Implication

variable {A : Type u} [CommRing A]

/-- Two algebra maps from a polynomial ring congruent on the variables are congruent everywhere -/
theorem _root_.solution {R S : Type*} [CommRing R] [CommRing S] [Algebra R S] {σ : Type*}
    (α β : MvPolynomial σ R →ₐ[R] S) (J : Ideal S) (h : ∀ i, α (X i) - β (X i) ∈ J)
    (p : MvPolynomial σ R) : α p - β p ∈ J := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes, AlgHom.commutes, sub_self]
    exact J.zero_mem
  | add p q hp hq =>
    rw [map_add, map_add, add_sub_add_comm]
    exact J.add_mem hp hq
  | mul_X p i hp =>
    have e : α (p * X i) - β (p * X i) =
        α p * (α (X i) - β (X i)) + (α p - β p) * β (X i) := by
      rw [map_mul, map_mul]; ring
    rw [e]
    exact J.add_mem (J.mul_mem_left _ (h i)) (J.mul_mem_right _ hp)

end Implication

end WeilConjectures.ArtinApprox
end

end
