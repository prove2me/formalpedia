-- Prove2me | solution 1 for POLY.exists_isMaximal_notMem_lt_absNorm
-- status  : ACCEPTED   (prove)
-- author  : @mandolin
-- created : 2026-12-13T21:58:47.248617+00:00
-- url     : https://prove2.me/submissions/db88964a-6f3f-4d89-ae1c-e6c3793eecc0

import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Identities
import Mathlib.Algebra.Polynomial.Monomial
import Mathlib.Analysis.Polynomial.CauchyBound
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.NumberTheory.NumberField.House
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.RingTheory.Ideal.IsPrimary
import Mathlib.RingTheory.Ideal.Norm.AbsNorm
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.RingTheory.Polynomial.IntegralNormalization
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Definitions.hex_40.hex_37.Def_FourCubesMinimum_POLY_Irreducibility_HilbertResolvent
import Definitions.hex_e4.hex_8e.Def_FourCubesMinimum_POLY_Irreducibility_HilbertIntegral

set_option autoImplicit false


section
/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file third-party/TauCeti-LICENSE.
Authors: Bastiaan J Braams
Adapted for the Prove2Me environment on Lean 4.33.1.
-/




/-!
# Hilbert's irreducibility theorem: the `𝔭`-adic argument

Let `K` be a number field with ring of integers `𝓞 K`, and let `G ∈ 𝓞 K[t][y]` be monic in `y`,
separable over `K(t)`, without a root in `K[t]`. Then some specialization `G(n, y)`, `n ∈ ℤ`, has
no root in `𝓞 K`. Together with the resolvent reduction
(`POLY.Polynomial.exists_monic_separable_resolvent`) this gives Hilbert's irreducibility theorem
for one specialization: a monic irreducible `F ∈ K[t][x]` has an irreducible specialization
`F(t₀, x)` at some integer `t₀`. The rest of Hilbert's theorem (arithmetic progressions, several
parameters and variables) is derived from this in `POLY.Irreducibility.Hilbert`.

The proof is a `𝔭`-adic variant of Dörge's argument (Prasolov, pp. 65–68). Choose `t₁ ∈ ℤ` at
which the resultant of `G` and `∂G/∂y` does not vanish, and a prime `𝔭` of large norm `q` not
dividing its value. Suppose that `G(t₁ + q s, y)` has a root `μ_s ∈ 𝓞 K` for every `s < L`.
Modulo `𝔭` the root `μ_s` is a simple root of `G(t₁, y)`; by the pigeonhole principle many `s`
share the residue class. Within a class, Hensel lifting along the parameter
(`POLY.Polynomial.exists_forall_sub_sum_mem_pow`) gives `μ_s ≡ c(s) (mod 𝔭^m)` for a polynomial
`c` of degree less than `m`. Hence for any `m + 1` points of the class the determinant `Δ` of the
matrix with rows `(1, s, …, s^(m-1), μ_s)` lies in `𝔭^m`, so its norm is divisible by `q^m`,
while the house of `Δ` is `O(q^D)` with `D` independent of `q`. For `m > [K : ℚ] D` and `q`
large this forces `Δ = 0`: all points of the class lie on one polynomial `P` of degree less than
`m`, and then `G(t, P((t - t₁)/q))` has more roots than its degree, so `P((t - t₁)/q)` is a root
of `G` in `K[t]`.

## Main results

* `POLY.house_det_le`: the house of a determinant with bounded columns.
* `POLY.house_le_of_monic_of_eval_eq_zero`: Cauchy's bound for the house of a root.
* `POLY.exists_isMaximal_notMem_lt_absNorm`: maximal ideals of large norm avoiding an element.
* `POLY.det_eq_zero_of_sub_sum_mem_pow`: the vanishing of the determinant `Δ`.
* `POLY.exists_degree_lt_forall_eval_eq`: the points of one residue class lie on one polynomial.
* `POLY.Polynomial.exists_forall_eval_ne_zero`: the root version stated above.
* `POLY.Polynomial.exists_map_eq_scaleRoots`: clearing denominators of a monic polynomial.
* `POLY.Polynomial.exists_irreducible_map_evalRingHom`: Hilbert's irreducibility theorem for one
  specialization.

## References

* V. V. Prasolov, *Polynomials*, Springer (2004), Theorem 2.4.1, p. 65, with Dörge's proof on
  pp. 65–68 (the archimedean form of the argument: divided differences of a branch of the
  algebraic function at integer points).
* A. Schinzel, *Polynomials with special regard to reducibility*, Cambridge University Press
  (2000), Section 1.9, Lemma 2, p. 77 (the resolvent reduction).
-/


open Polynomial NumberField

namespace POLY

namespace Polynomial







end Polynomial

section NumberField

variable {K : Type*} [Field K] [NumberField K]















/-- There are maximal ideals of `𝓞 K` of arbitrarily large norm not containing a given nonzero
element. -/
theorem _root_.solution {c : 𝓞 K} (hc : c ≠ 0) (Q : ℝ) :
    ∃ P : Ideal (𝓞 K), P.IsMaximal ∧ c ∉ P ∧ Q < Ideal.absNorm P := by
  have hN : (Algebra.norm ℤ c).natAbs ≠ 0 := Int.natAbs_ne_zero.2 ((Algebra.norm_ne_zero_iff).2 hc)
  obtain ⟨p, hpge, hp⟩ := Nat.exists_infinite_primes (max ⌈Q⌉₊ (Algebra.norm ℤ c).natAbs + 1)
  set e := Module.finrank ℤ (𝓞 K)
  have he : 0 < e := Module.finrank_pos
  have hspan : Ideal.absNorm (Ideal.span {(p : 𝓞 K)}) = p ^ e := by
    rw [Ideal.absNorm_span_singleton, ← map_natCast (algebraMap ℤ (𝓞 K)),
      Algebra.norm_algebraMap]
    simp [e, Int.natAbs_pow]
  have hne : Ideal.span {(p : 𝓞 K)} ≠ ⊤ := fun h ↦ by
    rw [h, Ideal.absNorm_top] at hspan
    exact (Nat.one_lt_pow he.ne' hp.one_lt).ne hspan
  obtain ⟨P, hPm, hle⟩ := Ideal.exists_le_maximal _ hne
  obtain ⟨i, -, hi⟩ := (Nat.dvd_prime_pow hp).1 (hspan ▸ Ideal.absNorm_dvd_absNorm_of_le hle)
  have hi0 : i ≠ 0 := by
    rintro rfl
    exact hPm.ne_top (Ideal.absNorm_eq_one_iff.1 (by simpa using hi))
  have hpP : p ≤ Ideal.absNorm P := hi ▸ Nat.le_self_pow hi0 p
  refine ⟨P, hPm, fun hcP ↦ ?_, ?_⟩
  · have hdvd : Ideal.absNorm P ∣ (Algebra.norm ℤ c).natAbs := by
      rw [← Ideal.absNorm_span_singleton]
      exact Ideal.absNorm_dvd_absNorm_of_le ((Ideal.span_singleton_le_iff_mem _).2 hcP)
    have : p ≤ (Algebra.norm ℤ c).natAbs := Nat.le_of_dvd (Nat.pos_of_ne_zero hN)
      ((hi ▸ dvd_pow_self p hi0).trans hdvd)
    omega
  · calc Q ≤ ⌈Q⌉₊ := Nat.le_ceil Q
      _ < Ideal.absNorm P := by exact_mod_cast (by omega : ⌈Q⌉₊ < Ideal.absNorm P)









end NumberField


namespace Polynomial

open NumberField

variable {K : Type*} [Field K] [NumberField K]



























end Polynomial

end POLY

end
