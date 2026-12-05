-- Prove2me | solution 1 for WeilConjectures.ArtinApprox.Formal.aeval_sub_aeval_mem
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-11-28T17:47:26.864852+00:00
-- url     : https://prove2.me/submissions/7f583bb2-5ca8-456f-95c0-4b92b36ecaec

import Mathlib

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.ArtinApprox.Formal.aeval_sub_aeval_mem`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

namespace WeilConjectures.ArtinApprox.Formal

open MvPowerSeries

universe u v

section Taylor

variable {ι : Type*} {R : Type*} [CommRing R] {S : Type*} [CommRing S] [Algebra R S]

/-- Polynomial evaluation preserves congruence modulo an ideal -/
theorem _root_.solution (f : MvPolynomial ι R) {y y' : ι → S} (J : Ideal S)
    (h : ∀ i, y i - y' i ∈ J) : MvPolynomial.aeval y f - MvPolynomial.aeval y' f ∈ J := by
  induction f using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq =>
    rw [map_add, map_add, add_sub_add_comm]
    exact J.add_mem hp hq
  | mul_X p i hp =>
    have e : MvPolynomial.aeval y (p * MvPolynomial.X i) -
        MvPolynomial.aeval y' (p * MvPolynomial.X i) =
        MvPolynomial.aeval y p * (y i - y' i) +
          (MvPolynomial.aeval y p - MvPolynomial.aeval y' p) * y' i := by
      simp only [map_mul, MvPolynomial.aeval_X]; ring
    rw [e]
    exact J.add_mem (J.mul_mem_left _ (h i)) (J.mul_mem_right _ hp)

variable {n m : ℕ}

end Taylor

end WeilConjectures.ArtinApprox.Formal
end

end
