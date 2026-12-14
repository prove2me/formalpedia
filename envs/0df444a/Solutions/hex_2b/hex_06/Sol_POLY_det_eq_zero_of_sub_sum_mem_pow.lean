-- Prove2me | solution 1 for POLY.det_eq_zero_of_sub_sum_mem_pow
-- status  : ACCEPTED   (prove)
-- author  : @mandolin
-- created : 2026-12-13T22:20:54.817893+00:00
-- url     : https://prove2.me/submissions/e0adc0fa-d7fd-42c7-9db9-1fb6bf6f5994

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
import Theorems.hex_f5.hex_45.Thm_POLY_Matrix_det_mem_of_forall_sub_sum_mem
import Theorems.hex_33.hex_3f.Thm_POLY_absNorm_pow_le_abs_norm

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

/-- The house is submultiplicative over finite products. -/
private theorem house_finsetProd_le {ι : Type*} (s : Finset ι) (f : ι → K) :
    house (∏ i ∈ s, f i) ≤ ∏ i ∈ s, house (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (house_intCast (K := K) 1).le
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact (house_mul_le _ _).trans
      (mul_le_mul_of_nonneg_left ih (house_nonneg _))

/-- The house of `±x` is the house of `x`. -/
private theorem house_units_zsmul (u : ℤˣ) (x : K) : house (u • x) = house x := by
  rcases Int.units_eq_one_or u with rfl | rfl
  · simp
  · rw [Units.neg_smul, one_smul]
    simp [house]

/-- **Bound for the house of a determinant** in terms of bounds `b j` for the houses of the
entries of the columns `j`. -/
private theorem house_det_le {n : Type*} [Fintype n] [DecidableEq n] (M : Matrix n n K) (b : n → ℝ)
    (hb : ∀ i j, house (M i j) ≤ b j) :
    house M.det ≤ (Fintype.card n).factorial * ∏ j, b j := by
  rw [Matrix.det_apply]
  refine (house_sum_le_sum_house _ _).trans ?_
  calc ∑ σ : Equiv.Perm n, house (Equiv.Perm.sign σ • ∏ i, M (σ i) i)
      ≤ ∑ _σ : Equiv.Perm n, ∏ j, b j := by
        refine Finset.sum_le_sum fun σ _ ↦ ?_
        rw [house_units_zsmul]
        exact (house_finsetProd_le _ _).trans
          (Finset.prod_le_prod (fun _ _ ↦ house_nonneg _) fun j _ ↦ hb _ _)
    _ = _ := by simp [Fintype.card_perm]

/-- The absolute value of the norm of an algebraic number is at most its house to the power of
the degree. -/
private theorem abs_norm_le_house_pow (x : K) :
    |(Algebra.norm ℚ x : ℝ)| ≤ house x ^ Module.finrank ℚ K := by
  obtain ⟨σ⟩ := (inferInstance : Nonempty (K →+* ℂ))
  have h := norm_norm_le_norm_mul_house_pow x σ
  have hpos : 0 < Module.finrank ℚ K := Module.finrank_pos
  rw [← Nat.sub_add_cancel hpos, pow_succ, mul_comm]
  calc |(Algebra.norm ℚ x : ℝ)| = ‖Algebra.norm ℚ x‖ := by
        rw [← Real.norm_eq_abs, Rat.norm_cast_real]
    _ ≤ _ := h.trans (mul_le_mul_of_nonneg_right (norm_embedding_le_house x σ)
      (pow_nonneg (house_nonneg _) _))











/-- **The vanishing of the determinant.** Let `x₀, …, x_m < L` be natural numbers and
`y₀, …, y_m ∈ 𝓞 K` with `y_i ≡ ∑_{j < m} c_j x_i^j (mod 𝔭^m)` and house at most `M`. If
`((m + 1)! L^(m²) M)^[K : ℚ] < N(𝔭)^m`, then the matrix with rows `(1, x_i, …, x_i^(m-1), y_i)`
is singular. -/
theorem _root_.solution {P : Ideal (𝓞 K)} {m L : ℕ} (x : Fin (m + 1) → ℕ)
    (hx : ∀ i, x i < L) (y : Fin (m + 1) → 𝓞 K) (c : Fin m → 𝓞 K)
    (hc : ∀ i, y i - ∑ j, c j * (x i : 𝓞 K) ^ (j : ℕ) ∈ P ^ m) {M : ℝ}
    (hy : ∀ i, house (algebraMap (𝓞 K) K (y i)) ≤ M)
    (hlt : ((m + 1).factorial * ((L : ℝ) ^ m) ^ m * M) ^ Module.finrank ℚ K <
      (Ideal.absNorm P : ℝ) ^ m) :
    (Matrix.of fun i j ↦ (Fin.snoc (α := fun _ ↦ 𝓞 K) (fun j' : Fin m ↦ (x i : 𝓞 K) ^ (j' : ℕ))
      (y i) j : 𝓞 K)).det = 0 := by
  set Mx := Matrix.of fun i j ↦ (Fin.snoc (α := fun _ ↦ 𝓞 K)
    (fun j' : Fin m ↦ (x i : 𝓞 K) ^ (j' : ℕ)) (y i) j : 𝓞 K)
  by_contra h0
  have hmem : Mx.det ∈ P ^ m := POLY.Matrix.det_mem_of_forall_sub_sum_mem Mx c fun i ↦ by
    simpa [Mx] using hc i
  have hge := absNorm_pow_le_abs_norm hmem h0
  have hL : 1 ≤ L := Nat.one_le_iff_ne_zero.2 fun h ↦ by simpa [h] using hx 0
  have hhouse : house (algebraMap (𝓞 K) K Mx.det) ≤
      (m + 1).factorial * (((L : ℝ) ^ m) ^ m * M) := by
    rw [RingHom.map_det]
    have := house_det_le ((algebraMap (𝓞 K) K).mapMatrix Mx)
      (Fin.snoc (α := fun _ ↦ ℝ) (fun _ ↦ (L : ℝ) ^ m) M) fun i j ↦ by
        refine Fin.lastCases ?_ (fun j ↦ ?_) j
        · simpa [Mx] using hy i
        · simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Mx, Matrix.of_apply,
            Fin.snoc_castSucc, map_pow, map_natCast]
          rw [← Nat.cast_pow, ← Int.cast_natCast, house_intCast, Int.cast_abs, Int.cast_natCast,
            abs_of_nonneg (Nat.cast_nonneg _), Nat.cast_pow]
          exact (pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast (hx i).le) _).trans
            (pow_le_pow_right₀ (by exact_mod_cast hL) j.2.le)
    simpa [Fin.prod_univ_castSucc] using this
  have hM : 0 ≤ M := (house_nonneg _).trans (hy 0)
  have := (abs_norm_le_house_pow (algebraMap (𝓞 K) K Mx.det)).trans
    (pow_le_pow_left₀ (house_nonneg _) hhouse _)
  rw [← mul_assoc] at this
  exact absurd (hge.trans this) (not_le.2 hlt)





end NumberField


namespace Polynomial

open NumberField

variable {K : Type*} [Field K] [NumberField K]



























end Polynomial

end POLY

end
