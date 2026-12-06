-- Prove2me | Definitions.hex_73.hex_c3.Def_FiniteFields_LinearAlgebra_Fredholm
-- name    : FiniteFields_LinearAlgebra_Fredholm
-- status  : Definition
-- author  : @Idealson
-- created : 2026-11-30T14:38:35.163162+00:00
-- url     : https://prove2.me/theorems/73c3232a-9111-5893-9afa-3c545a1effc5
-- title:
--   Fredholm determinants det(1 − Xu) of endomorphisms of finite free modules and their logarithmic derivatives
-- statement:
--   Let $R$ be a commutative ring and $u$ an endomorphism of a finite free $R$-module $M$.
--   - `fredholmDeterminant u` $=\det(1-Xu)\in R[X]$, defined as the reverse of the characteristic polynomial and computed as a determinant in any basis; constant coefficient $1$, linear coefficient $-\operatorname{tr}u$.
--   - Jacobi's formula for the derivative of a determinant (through the adjugate); `fredholmLogDerivative u` $=-\frac{d}{dX}\det(1-Xu)/\det(1-Xu)\in R[[X]]$, given by the adjugate formula, with constant coefficient $\operatorname{tr}u$.
--   - `finiteRankFredholmDeterminant a b` $=\det(1-X\,ba)$ for $a:M\to N$, $b:N\to M$, symmetric in $a$ and $b$.
--
--   Only this finite-dimensional algebraic normalization is in the file.
-- source:
--   Standard (characteristic polynomial, Jacobi's formula). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Trace
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Inverse

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Fredholm determinants det(1 − Xu) of endomorphisms of finite free modules and their logarithmic derivatives -/

noncomputable section

open Module Polynomial PowerSeries

namespace FiniteFields.LinearAlgebra

universe u v w

variable {R : Type u} {M : Type v} [CommRing R]
variable [AddCommGroup M] [Module R M] [Module.Free R M] [Module.Finite R M]

private theorem derivative_det {ι : Type w} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι R[X]) :
    A.det.derivative =
      ∑ j, (A.updateCol j fun i => (A i j).derivative).det := by
  rw [Matrix.det_apply', map_sum]
  simp_rw [Polynomial.derivative_mul, Polynomial.derivative_intCast, zero_mul, zero_add,
    Polynomial.derivative_prod_finset]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [Matrix.det_apply']
  apply Finset.sum_congr rfl
  intro σ _
  congr 1
  simp only [Matrix.updateCol_apply, Finset.prod_ite]
  rw [mul_comm]
  congr 1
  · have hsingle : Finset.univ.filter (fun x : ι => x = j) = {j} := by
      ext i
      simp
    rw [hsingle, Finset.prod_singleton]
  · apply Finset.prod_congr
    · ext i
      simp [eq_comm]
    · simp

private theorem derivative_det_eq_trace_adjugate {ι : Type w} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι R[X]) :
    A.det.derivative =
      Matrix.trace (A.adjugate *
        Matrix.of fun i j => (A i j).derivative) := by
  rw [derivative_det]
  apply Finset.sum_congr rfl
  intro j _
  rw [← Matrix.cramer_apply, Matrix.cramer_eq_adjugate_mulVec]
  rfl

/-- The Fredholm determinant `det(1 - X u)`, as the reverse of the characteristic polynomial. -/
def fredholmDeterminant (u : Module.End R M) : R[X] :=
  u.charpoly.reverse

theorem fredholmDeterminant_eq_det (u : Module.End R M) {ι : Type w}
    [Fintype ι] [DecidableEq ι] (b : Basis ι R M) :
    fredholmDeterminant u =
      Matrix.det (1 - (X : R[X]) • (LinearMap.toMatrix b b u).map Polynomial.C) := by
  rw [fredholmDeterminant, ← LinearMap.charpoly_toMatrix u b,
    Matrix.reverse_charpoly, Matrix.charpolyRev]

@[simp]
theorem fredholmDeterminant_coeff_zero (u : Module.End R M) :
    (fredholmDeterminant u).coeff 0 = 1 := by
  let b := Module.Free.chooseBasis R M
  rw [fredholmDeterminant_eq_det u b, coeff_zero_eq_eval_zero]
  exact Matrix.eval_charpolyRev

@[simp]
theorem fredholmDeterminant_coeff_one (u : Module.End R M) :
    (fredholmDeterminant u).coeff 1 = -LinearMap.trace R M u := by
  let b := Module.Free.chooseBasis R M
  rw [fredholmDeterminant, ← LinearMap.charpoly_toMatrix u b,
    Matrix.reverse_charpoly, Matrix.coeff_charpolyRev_eq_neg_trace,
    LinearMap.trace_eq_matrix_trace R b]

theorem fredholmDeterminant_derivative_eval_zero (u : Module.End R M) :
    (fredholmDeterminant u).derivative.eval 0 = -LinearMap.trace R M u := by
  rw [← coeff_zero_eq_eval_zero, Polynomial.coeff_derivative]
  simp

theorem neg_derivative_fredholmDeterminant_eq_trace_adjugate (u : Module.End R M)
    {ι : Type w} [Fintype ι] [DecidableEq ι] (b : Basis ι R M) :
    -(fredholmDeterminant u).derivative =
      Matrix.trace
        ((1 - (X : R[X]) • (LinearMap.toMatrix b b u).map Polynomial.C).adjugate *
          (LinearMap.toMatrix b b u).map Polynomial.C) := by
  rw [fredholmDeterminant_eq_det u b, derivative_det_eq_trace_adjugate]
  let A : Matrix ι ι R := LinearMap.toMatrix b b u
  let B : Matrix ι ι R[X] := 1 - (X : R[X]) • A.map Polynomial.C
  change -Matrix.trace (B.adjugate * Matrix.of fun i j => (B i j).derivative) =
    Matrix.trace (B.adjugate * A.map Polynomial.C)
  have hderiv : (Matrix.of fun i j => (B i j).derivative) = -(A.map Polynomial.C) := by
    apply Matrix.ext
    intro i j
    by_cases hij : i = j <;> simp [B, Matrix.one_apply, Matrix.smul_apply, hij]
  rw [hderiv, Matrix.mul_neg, Matrix.trace_neg, neg_neg]

/-- The logarithmic derivative `-d/dX det(1 - X u) / det(1 - X u)`, as a power series. -/
def fredholmLogDerivative (u : Module.End R M) : R⟦X⟧ :=
  -(PowerSeries.derivative R (fredholmDeterminant u : R⟦X⟧)) *
    PowerSeries.invOfUnit (fredholmDeterminant u : R⟦X⟧) 1

theorem logDerivative_fredholmDeterminant (u : Module.End R M)
    {ι : Type w} [Fintype ι] [DecidableEq ι] (b : Basis ι R M) :
    fredholmLogDerivative u =
      ((Matrix.trace
          ((1 - (X : R[X]) • (LinearMap.toMatrix b b u).map Polynomial.C).adjugate *
            (LinearMap.toMatrix b b u).map Polynomial.C) : R[X]) : R⟦X⟧) *
        PowerSeries.invOfUnit (fredholmDeterminant u : R⟦X⟧) 1 := by
  rw [fredholmLogDerivative, PowerSeries.derivative_coe]
  congr 1
  exact congrArg (fun p : R[X] => (p : R⟦X⟧))
    (neg_derivative_fredholmDeterminant_eq_trace_adjugate u b)

@[simp]
theorem fredholmLogDerivative_coeff_zero (u : Module.End R M) :
    PowerSeries.coeff 0 (fredholmLogDerivative u) = LinearMap.trace R M u := by
  rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, fredholmLogDerivative, map_mul, map_neg,
    PowerSeries.constantCoeff_invOfUnit]
  simp only [inv_one, Units.val_one, mul_one]
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_derivative,
    Polynomial.coeff_coe]
  simp

section FiniteRank

variable {N : Type w} [AddCommGroup N] [Module R N] [Module.Free R N] [Module.Finite R N]

/-- `det(1 - X (b ∘ a))` for `a : M → N` and `b : N → M`. -/
def finiteRankFredholmDeterminant (a : M →ₗ[R] N) (b : N →ₗ[R] M) : R[X] :=
  fredholmDeterminant (b.comp a)

theorem finiteRankFredholmDeterminant_swap (a : M →ₗ[R] N) (b : N →ₗ[R] M) :
    finiteRankFredholmDeterminant a b = finiteRankFredholmDeterminant b a := by
  classical
  let bM := Module.Free.chooseBasis R M
  let bN := Module.Free.chooseBasis R N
  rw [finiteRankFredholmDeterminant, finiteRankFredholmDeterminant,
    fredholmDeterminant_eq_det _ bM, fredholmDeterminant_eq_det _ bN,
    LinearMap.toMatrix_comp bM bN bM b a,
    LinearMap.toMatrix_comp bN bM bN a b]
  let A := LinearMap.toMatrix bM bN a
  let B := LinearMap.toMatrix bN bM b
  simpa [A, B, Matrix.map_mul, Matrix.smul_mul] using
    Matrix.det_one_sub_mul_comm ((X : R[X]) • B.map Polynomial.C) (A.map Polynomial.C)

end FiniteRank

end FiniteFields.LinearAlgebra


