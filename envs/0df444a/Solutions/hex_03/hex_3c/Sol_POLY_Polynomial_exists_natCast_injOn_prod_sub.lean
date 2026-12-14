-- Prove2me | solution 1 for POLY.Polynomial.exists_natCast_injOn_prod_sub
-- status  : ACCEPTED   (prove)
-- author  : @mandolin
-- created : 2026-12-13T21:04:07.80568+00:00
-- url     : https://prove2.me/submissions/02788b97-5bce-4431-bb2a-f3a560056d54

import Mathlib.FieldTheory.Galois.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.RingTheory.Polynomial.IntegralNormalization
import Definitions.hex_40.hex_37.Def_FourCubesMinimum_POLY_Irreducibility_HilbertResolvent

set_option autoImplicit false


section
/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file third-party/TauCeti-LICENSE.
Authors: Bastiaan J Braams
Adapted for the Prove2Me environment on Lean 4.33.1.
-/



/-!
# The resolvent reduction for Hilbert's irreducibility theorem

Let `A` be an integrally closed domain of characteristic zero with fraction field `K`, and let
`F ∈ A[x]` be monic and irreducible over `K`, of degree `n`, with roots `α₁, …, α_n` in a
splitting field `E`. For an integer `c`, the **subset-product resolvent**
`R(y) = ∏_S (y - ∏_{i ∈ S} (c - α_i))`, the product over the proper nonempty sub-multisets `S`
of the roots, has coefficients in `A`. For a suitable `c` the values `∏_{i ∈ S} (c - α_i)` are
pairwise distinct, and then `R` has no root in `K`: a root would be fixed by the Galois group,
so the factor `∏_{i ∈ S} (x - α_i)` of `F` would have coefficients in `K`. Conversely, if a
specialization `F_φ` of `F` under a ring homomorphism `φ : A →+* L` to a field factors with a
monic factor `G` of degree `d`, `0 < d < n`, then `G(c)` is a root of the specialization `R_φ`:
extending `φ` to the integral closure of `A` in `E` identifies the roots of `F_φ` with the
images of the `α_i`. Hence the irreducibility of `F_φ` follows from `R_φ` having no root in `L`.
This reduces Hilbert's irreducibility theorem to its statement for the absence of roots.

## Main definitions

* `POLY.Polynomial.subsetProdResolvent c n M`: the polynomial
  `∏_{0 < d < n} ∏_{S ≤ M, |S| = d} (y - ∏_{a ∈ S} (c - a))`.

## Main results

* `POLY.Polynomial.exists_ringHom_comp_algebraMap_eq`: a homomorphism from a domain to a field
  extends to an integral extension domain, with values in an algebraic closure.
* `POLY.Polynomial.irreducible_integralNormalization_iff`: over a field the integral
  normalization of a nonzero polynomial is irreducible exactly when the polynomial is.
* `POLY.Polynomial.separable_subsetProdResolvent`: the resolvent is separable when the products
  are pairwise distinct.
* `POLY.Polynomial.exists_monic_separable_resolvent` and `POLY.Polynomial.exists_monic_resolvent`:
  the resolvent reduction.

## References

* A. Schinzel, *Polynomials with special regard to reducibility*, Cambridge University Press
  (2000), Section 1.9, Lemma 2, p. 77 (the reduction of irreducibility to the absence of zeros,
  there via Theorem 15; used in the proof of Theorem 46, p. 300).
-/


open Polynomial

namespace POLY.Polynomial

universe u v

variable {T U : Type*} [CommRing T] [CommRing U]









/-- The value at `c` of `∏_{a ∈ S} (X - a)` is `∏_{a ∈ S} (c - a)`. -/
private theorem eval_prod_X_sub_C (c : T) (S : Multiset T) :
    (S.map fun a ↦ X - C a).prod.eval c = (S.map (c - ·)).prod := by
  simp [eval_multiset_prod, Multiset.map_map]



/-- In characteristic zero there is a natural number `c` for which the products
`∏_{a ∈ S} (c - a)` over the sub-multisets `S ≤ M` are pairwise distinct. -/
theorem _root_.solution {E : Type*} [Field E] [CharZero E] (M : Multiset E) :
    ∃ c : ℕ, ∀ S ∈ M.powerset, ∀ S' ∈ M.powerset,
      (S.map ((c : E) - ·)).prod = (S'.map ((c : E) - ·)).prod → S = S' := by
  classical
  let P : Multiset E → E[X] := fun S ↦ (S.map fun a ↦ X - C a).prod
  let B : Finset E := (M.powerset.toFinset ×ˢ M.powerset.toFinset).biUnion
    fun p ↦ (P p.1 - P p.2).roots.toFinset
  obtain ⟨c, hc⟩ : ∃ c : ℕ, (c : E) ∉ B := by
    by_contra! h
    exact Set.infinite_univ (α := ℕ)
      ((B.finite_toSet.preimage Nat.cast_injective.injOn).subset fun n _ ↦ h n)
  refine ⟨c, fun S hS S' hS' h ↦ by_contra fun hne ↦ hc ?_⟩
  have hP : P S - P S' ≠ 0 := fun h0 ↦ hne <| by
    simpa [P, roots_multiset_prod_X_sub_C] using congrArg roots (sub_eq_zero.1 h0)
  refine Finset.mem_biUnion.2 ⟨(S, S'), by simp [hS, hS'], ?_⟩
  simp [P, hP, eval_prod_X_sub_C, h]

section Galois

variable {A K E : Type*} [CommRing A] [Field K] [Field E] [Algebra A K] [Algebra K E]
  [Algebra A E] [IsScalarTower A K E] [IsGalois K E] [FiniteDimensional K E]







end Galois



section Integral

variable {A E : Type*} [CommRing A] [Field E] [Algebra A E]







end Integral











end POLY.Polynomial

end
