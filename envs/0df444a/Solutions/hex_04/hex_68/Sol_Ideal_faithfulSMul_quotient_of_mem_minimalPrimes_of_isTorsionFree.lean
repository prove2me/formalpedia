-- Prove2me | solution 1 for Ideal.faithfulSMul_quotient_of_mem_minimalPrimes_of_isTorsionFree
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T22:10:57.684266+00:00
-- url     : https://prove2.me/submissions/5bcd26fa-15ce-44a6-bb42-45a27e57a96b

import Mathlib

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `Ideal.faithfulSMul_quotient_of_mem_minimalPrimes_of_isTorsionFree`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

/-- Torsion-freeness passes to quotients by minimal primes -/
theorem _root_.solution
    (R B : Type*) [CommRing R] [IsDomain R] [CommRing B] [Algebra R B]
    [Module.IsTorsionFree R B] {p : Ideal B} (hp : p ∈ minimalPrimes B) :
    FaithfulSMul R (B ⧸ p) := by
  rw [faithfulSMul_iff_algebraMap_injective, injective_iff_map_eq_zero]
  intro r hr
  by_contra hr0
  have hmem : algebraMap R B r ∈ p := by
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    exact hr
  have h1 : IsSMulRegular B r := (IsRegular.of_ne_zero hr0).isSMulRegular
  have hnzd : algebraMap R B r ∈ nonZeroDivisors B := by
    rw [mem_nonZeroDivisors_iff_left]
    intro x hx
    refine h1 ?_
    change r • x = r • (0 : B)
    rw [smul_zero, Algebra.smul_def]
    exact hx
  exact Set.disjoint_left.mp (Ideal.disjoint_nonZeroDivisors_of_mem_minimalPrimes hp) hmem hnzd

end
