-- Prove2me | solution 1 for POLY.Polynomial.exists_ringHom_comp_algebraMap_eq
-- status  : ACCEPTED   (prove)
-- author  : @mandolin
-- created : 2026-12-13T21:05:02.367384+00:00
-- url     : https://prove2.me/submissions/d9563c7f-bd1f-4693-8276-0d06fb502296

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















section Galois

variable {A K E : Type*} [CommRing A] [Field K] [Field E] [Algebra A K] [Algebra K E]
  [Algebra A E] [IsScalarTower A K E] [IsGalois K E] [FiniteDimensional K E]







end Galois

/-- A ring homomorphism `φ` from a domain `A` to a field `K'` extends, with values in an algebraic
closure of `K'`, to every domain `C` integral over `A` and containing it: take a prime of `C`
lying over the kernel of `φ` and embed the residue domain into the algebraic closure. -/
theorem _root_.solution {A C K' : Type*} [CommRing A] [IsDomain A] [CommRing C]
    [IsDomain C]
    [Algebra A C] [Algebra.IsIntegral A C] (hinj : Function.Injective (algebraMap A C))
    [Field K'] (φ : A →+* K') :
    ∃ ψ : C →+* AlgebraicClosure K',
      ψ.comp (algebraMap A C) = (algebraMap K' (AlgebraicClosure K')).comp φ := by
  have : (RingHom.ker φ).IsPrime := RingHom.ker_isPrime φ
  obtain ⟨Q, -, hQ, hQP⟩ := Ideal.exists_ideal_over_prime_of_isIntegral (RingHom.ker φ)
    (⊥ : Ideal C) (fun x hx ↦ by
      rw [Ideal.mem_comap, Ideal.mem_bot, ← map_zero (algebraMap A C)] at hx
      rw [hinj hx]; exact zero_mem _)
  set P := Q.comap (algebraMap A C)
  have hP : P = RingHom.ker φ := hQP
  let φ' : A ⧸ P →+* K' := Ideal.Quotient.lift P φ fun a ha ↦ by rwa [hP] at ha
  have hφ' : Function.Injective φ' := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨a⟩ ha
    exact Ideal.Quotient.eq_zero_iff_mem.2 (hP ▸ ha)
  have : P.IsPrime := hP ▸ inferInstance
  let ι := algebraMap K' (AlgebraicClosure K')
  let : Algebra (A ⧸ P) (AlgebraicClosure K') := (ι.comp φ').toAlgebra
  have : Module.IsTorsionFree (A ⧸ P) (AlgebraicClosure K') := .of_smul_eq_zero fun r m h ↦ by
    rw [Algebra.smul_def, mul_eq_zero] at h
    exact h.imp_left fun h ↦ hφ' (ι.injective (by simpa [RingHom.algebraMap_toAlgebra] using h))
  have : Module.IsTorsionFree (A ⧸ P) (C ⧸ Q) := .of_smul_eq_zero fun r m h ↦ by
    rw [Algebra.smul_def, mul_eq_zero] at h
    exact h.imp_left fun h ↦ Ideal.algebraMap_quotient_injective (by simpa using h)
  let ψ₀ : C ⧸ Q →ₐ[A ⧸ P] AlgebraicClosure K' := IsAlgClosed.lift
  refine ⟨ψ₀.toRingHom.comp (Ideal.Quotient.mk Q), ?_⟩
  ext a
  exact ψ₀.commutes (Ideal.Quotient.mk P a)

section Integral

variable {A E : Type*} [CommRing A] [Field E] [Algebra A E]







end Integral











end POLY.Polynomial

end
